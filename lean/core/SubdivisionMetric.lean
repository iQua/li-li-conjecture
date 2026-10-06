import RoutingMetric

/-! Every undirected subdivided route is collapsed with edge identities retained.
Backtracks at private vertices are removed; no temporal orientation is imposed. -/
namespace LiLi.SubdivisionMetric
open LiLi.WireNetwork LiLi.RoutingMetric

variable {V E : Type*} (tail head : E → V)

def canonicalTail (p : E × Bool) : V ⊕ E := Sum.inl (if p.2 then head p.1 else tail p.1)
def canonicalHead (p : E × Bool) : V ⊕ E := Sum.inr p.1

/-- Only the arbitrary reference orientation of the second half is changed. -/
def reorient {u v : V ⊕ E} :
    UWalk (PrivateSubdivision.subTail tail) (PrivateSubdivision.subHead head) u v →
      UWalk (canonicalTail tail head) (canonicalHead (V := V)) u v
  | .nil v => .nil v
  | .forward (e,false) p => .forward (e,false) (reorient p)
  | .forward (e,true) p => .backward (e,true) (reorient p)
  | .backward (e,false) p => .backward (e,false) (reorient p)
  | .backward (e,true) p => .forward (e,true) (reorient p)

theorem reorient_length (ell : E → ℤ) {u v : V ⊕ E}
    (p : UWalk (PrivateSubdivision.subTail tail) (PrivateSubdivision.subHead head) u v) :
    (reorient tail head p).length (fun e => ell e.1) = p.length (fun e => ell e.1) := by
  induction p with
  | nil => rfl
  | forward e p ih => cases e with | mk e b => cases b <;> exact congrArg (fun z : ℤ => ell e + z) ih
  | backward e p ih => cases e with | mk e b => cases b <;> exact congrArg (fun z : ℤ => ell e + z) ih

/-- Between original vertices, private degree-two nodes force pairs of half-edges. -/
def collapse : {u v : V} →
    UWalk (canonicalTail tail head) (canonicalHead (V := V)) (Sum.inl u) (Sum.inl v) →
      UWalk tail head u v
  | _,_,.nil _ => .nil _
  | _,_,.forward (e,false) (.backward (_,false) p) => collapse p
  | _,_,.forward (e,false) (.backward (_,true) p) => .forward e (collapse p)
  | _,_,.forward (e,true) (.backward (_,false) p) => .backward e (collapse p)
  | _,_,.forward (e,true) (.backward (_,true) p) => collapse p
termination_by u v p => p.hops
decreasing_by
  all_goals simp only [UWalk.hops]
  all_goals change p.hops < 1 + (1 + p.hops)
  all_goals omega

/-- Returning immediately along one old edge is harmless when lengths are nonnegative. -/
theorem collapse_length_le (ell : E → ℤ) (hell : ∀ e, 0 ≤ ell e) :
    ∀ {u v : V}
    (p : UWalk (canonicalTail tail head) (canonicalHead (V := V)) (Sum.inl u) (Sum.inl v)),
    2 * (collapse tail head p).length ell ≤ p.length (fun e => ell e.1)
  | _,_,.nil _ => by simp [collapse, UWalk.length]
  | _,_,.forward (e,false) (.backward (_,false) p) => by
      have hi := collapse_length_le ell hell p
      change 2 * (collapse tail head p).length ell ≤ p.length (fun e : E × Bool => ell e.1) at hi
      simp only [collapse, UWalk.length]
      change 2 * (collapse tail head p).length ell ≤ ell e + (ell e + p.length (fun e : E × Bool => ell e.1))
      exact hi.trans (by have he := hell e; omega)
  | _,_,.forward (e,false) (.backward (_,true) p) => by
      have hi := collapse_length_le ell hell p
      change 2 * (collapse tail head p).length ell ≤ p.length (fun e : E × Bool => ell e.1) at hi
      simp only [collapse, UWalk.length]
      change 2 * (ell e + (collapse tail head p).length ell) ≤ ell e + (ell e + p.length (fun e : E × Bool => ell e.1))
      nlinarith
  | _,_,.forward (e,true) (.backward (_,false) p) => by
      have hi := collapse_length_le ell hell p
      change 2 * (collapse tail head p).length ell ≤ p.length (fun e : E × Bool => ell e.1) at hi
      simp only [collapse, UWalk.length]
      change 2 * (ell e + (collapse tail head p).length ell) ≤ ell e + (ell e + p.length (fun e : E × Bool => ell e.1))
      nlinarith
  | _,_,.forward (e,true) (.backward (_,true) p) => by
      have hi := collapse_length_le ell hell p
      change 2 * (collapse tail head p).length ell ≤ p.length (fun e : E × Bool => ell e.1) at hi
      simp only [collapse, UWalk.length]
      change 2 * (collapse tail head p).length ell ≤ ell e + (ell e + p.length (fun e : E × Bool => ell e.1))
      exact hi.trans (by have he := hell e; omega)
termination_by u v p => p.hops
decreasing_by
  all_goals simp only [UWalk.hops]
  all_goals change p.hops < 1 + (1 + p.hops)
  all_goals omega

theorem subdivision_walk_lower (ell : E → ℤ) (hell : ∀ e, 0 ≤ ell e)
    {u v : V} (d : ℤ) (hd : ∀ p : UWalk tail head u v, d ≤ p.length ell)
    (p : UWalk (PrivateSubdivision.subTail tail) (PrivateSubdivision.subHead head)
      (Sum.inl u) (Sum.inl v)) : 2*d ≤ p.length (fun e => ell e.1) := by
  have h₁ := hd (collapse tail head (reorient tail head p))
  have h₂ := collapse_length_le tail head ell hell (reorient tail head p)
  rw [reorient_length] at h₂
  omega

theorem subdivision_budget [Fintype E] (ell : E → ℤ) :
    (∑ e : E × Bool, ell e.1) = 2 * ∑ e, ell e := by
  simp [Fintype.sum_prod_type, Finset.mul_sum, two_mul]

/-- The original fractional certificate survives subdivision for arbitrary real
route weights and arbitrary undirected walks on the simple subdivided graph. -/
theorem subdivision_fractional_weak_duality
    {I : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (source sink : I → V) (P : I → Type*) [∀ i, Fintype (P i)]
    (ell : E → ℤ) (dist : I → ℤ)
    (ell_nonneg : ∀ e, 0 ≤ ell e) (dist_nonneg : ∀ i, 0 ≤ dist i)
    (old_path_lower : ∀ i, ∀ p : UWalk tail head (source i) (sink i), dist i ≤ p.length ell)
    (route : ∀ i, P i → UWalk (PrivateSubdivision.subTail tail) (PrivateSubdivision.subHead head)
      (Sum.inl (source i)) (Sum.inl (sink i)))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (flow_nonneg : ∀ i p, 0 ≤ flow i p)
    (demand : ∀ i, r ≤ ∑ p, flow i p)
    (shared_capacity : ∀ e : E × Bool,
      (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * (∑ i, (dist i : ℝ)) ≤ ∑ e, (ell e : ℝ) := by
  have path_lower : ∀ i p, (2 * dist i : ℤ) ≤ (route i p).length (fun e => ell e.1) := by
    intro i p
    exact subdivision_walk_lower tail head ell ell_nonneg (dist i) (old_path_lower i) (route i p)
  have h := fractional_weak_duality P flow
    (fun i p e => ((route i p).edgeUsage e : ℝ)) (fun e : E × Bool => (ell e.1 : ℝ))
    (fun _ => 1) (fun i => (2 * dist i : ℤ)) r flow_nonneg
    (fun _ _ _ => Nat.cast_nonneg _) (fun e => by exact_mod_cast ell_nonneg e.1)
    (fun i => by exact_mod_cast (show 0 ≤ 2 * dist i by have := dist_nonneg i; omega))
    demand
    (by
      intro i p
      rw [← UWalk.length_eq_real_usage]
      exact_mod_cast path_lower i p)
    shared_capacity
  have hleft : (∑ i, ((2 * dist i : ℤ) : ℝ)) = 2 * ∑ i, (dist i : ℝ) := by
    simp [Finset.mul_sum]
  have hright : (∑ e : E × Bool, (ell e.1 : ℝ) * 1) = 2 * ∑ e, (ell e : ℝ) := by
    simp [Fintype.sum_prod_type, Finset.mul_sum, two_mul]
  rw [hleft, hright] at h
  nlinarith

#print axioms collapse
#print axioms subdivision_walk_lower
#print axioms subdivision_fractional_weak_duality

end LiLi.SubdivisionMetric

import V2.Metric
import InputFamily

namespace V2
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators

private theorem sum_array {A : Type} [Inhabited A] (a : Array A) (f : A → Nat) :
    (∑ i : Fin a.size, f a[i.val]!) = a.foldl (fun b x => b+f x) 0 := by
  have h : List.ofFn (fun (i : Fin a.size) => f a[i.val]!) = a.toList.map f := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hpos : i < a.size := by simpa using hi
      simp [getElem!_pos, hpos]
  rw [← List.sum_ofFn, h, List.sum_eq_foldl, List.foldl_map, Array.foldl_toList]

theorem metricSound (c : Case) (q h : Nat) (hm : metricOK c q h = true) :
    (∀ i : Fin c.demands.size, potentialOK c i.val = true) ∧
    (∑ i : Fin c.demands.size, c.demands[i.val]!.lower) = h ∧
    (∑ e : Fin c.edges.size, w c e) = q := by
  simp only [metricOK, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨_, hp⟩, hq⟩, hh⟩
  refine ⟨fun i => (List.all_eq_true.mp hp) i.val (List.mem_range.mpr i.isLt), ?_, ?_⟩
  · exact (sum_array c.demands Demand.lower).trans hh
  · exact (sum_array c.edges Edge.w).trans hq

private theorem typedWalkLower {c : Case} {n : Nat} (G : EdgeGraph (Fin n) (Fin c.edges.size))
    (matchEdges : ∀ e, (G.endpoint e false).val = tail c e ∧ (G.endpoint e true).val = head c e)
    (i : Fin c.demands.size) (hp : potentialOK c i.val = true)
    {u v : Fin n} (p : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v) :
    (c.pot[i.val]!)[v.val]! ≤ (c.pot[i.val]!)[u.val]! + p.marks (w c) := by
  induction p with
  | nil => simp [UWalk.marks]
  | forward e p ih =>
    have hh := (okEdges c i.val e hp).2
    have hh' : (c.pot[i.val]!)[(G.endpoint e true).val]! ≤
        (c.pot[i.val]!)[(G.endpoint e false).val]! + w c e := by
      rw [(matchEdges e).1, (matchEdges e).2]
      exact hh
    simp only [UWalk.marks]
    omega
  | backward e p ih =>
    have hh := (okEdges c i.val e hp).1
    have hh' : (c.pot[i.val]!)[(G.endpoint e false).val]! ≤
        (c.pot[i.val]!)[(G.endpoint e true).val]! + w c e := by
      rw [(matchEdges e).1, (matchEdges e).2]
      exact hh
    simp only [UWalk.marks]
    omega

private theorem length_cast {V E : Type} {u v : V} {a b : E → V}
    (ell : E → Nat) (p : UWalk a b u v) :
    p.length (fun e => (ell e : Int)) = (p.marks ell : Int) := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [UWalk.length, UWalk.marks, ih]
  | backward e p ih => simp [UWalk.length, UWalk.marks, ih]

/-- Soundness of the integer metric certificate on the very same edge graph
and source/sink sites used by the concrete linear code. -/
theorem routingBoundOnGraph {c : Case} {n : Nat} (G : EdgeGraph (Fin n) (Fin c.edges.size))
    (source sink : Fin c.demands.size → Fin n)
    (me : ∀ e, (G.endpoint e false).val = tail c e ∧ (G.endpoint e true).val = head c e)
    (mt : ∀ i, (source i).val = c.demands[i.val]!.src ∧ (sink i).val = c.demands[i.val]!.dst)
    (q h : Nat) (hhpos : 0 < h) (hm : metricOK c q h = true)
    (P : Fin c.demands.size → Type) [∀ i, Fintype (P i)]
    (routes : ∀ i, P i → UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((routes i p).edgeUsage e : ℝ)) ≤ 1) :
    r ≤ (q : ℝ) / (h : ℝ) := by
  obtain ⟨hp, hh, hq⟩ := metricSound c q h hm
  have hpath (i : Fin c.demands.size) (p : P i) :
      (c.demands[i.val]!.lower : ℝ) ≤ ∑ e, (w c e : ℝ) * ((routes i p).edgeUsage e : ℝ) := by
    have a := typedWalkLower G me i (hp i) (routes i p)
    rw [(mt i).1, (mt i).2] at a
    have b := okEnds c i.val (hp i)
    dsimp at b
    have hd' : c.demands[i.val]!.lower ≤ (routes i p).marks (w c) := by omega
    have he := (routes i p).length_eq_real_usage (fun e => (w c e : Int))
    rw [length_cast] at he
    exact (show (c.demands[i.val]!.lower : ℝ) ≤ ((routes i p).marks (w c) : ℝ) by exact_mod_cast hd').trans (by simpa using he.le)
  have hv := fractional_weak_duality P flow
    (fun i p e => ((routes i p).edgeUsage e : ℝ))
    (fun e => (w c e : ℝ)) (fun _ => 1)
    (fun i => (c.demands[i.val]!.lower : ℝ)) r hf
    (by intros; positivity) (by intros; positivity) (by intros; positivity) hd hpath hc
  have hp' : 0 < (h : ℝ) := by exact_mod_cast hhpos
  exact (le_div_iff₀ hp').mpr (by simpa only [mul_one, ← Nat.cast_sum, hq, hh] using hv)

#print axioms routingBoundOnGraph
end V2

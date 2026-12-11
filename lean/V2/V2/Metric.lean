import V2.Core
import RoutingMetric

namespace V2
open LiLi.RoutingMetric
open scoped BigOperators

def tail (c : Case) (e : Fin c.edges.size) : Nat := c.edges[e.val]!.u
def head (c : Case) (e : Fin c.edges.size) : Nat := c.edges[e.val]!.v
def w (c : Case) (e : Fin c.edges.size) : Nat := c.edges[e.val]!.w

theorem okEdges (c : Case) (i : Nat) (j : Fin c.edges.size)
    (h : potentialOK c i = true) :
    let p := c.pot[i]!
    let e := c.edges[j.val]!
    p[e.u]! ≤ p[e.v]! + e.w ∧ p[e.v]! ≤ p[e.u]! + e.w := by
  unfold potentialOK at h
  split at h
  · simp at h
  · dsimp only [Id.run] at h
    split at h
    · simp at h
    · have hh := (Array.all_eq_true.mp h) j.val j.isLt
      have hindex : c.edges[j.val]! = c.edges[j.val] := by simp [getElem!_pos, j.isLt]
      rw [← hindex] at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.2, hh.2⟩

theorem okEnds (c : Case) (i : Nat) (h : potentialOK c i = true) :
    let p := c.pot[i]!
    let d := c.demands[i]!
    p[d.src]! = 0 ∧ d.lower ≤ p[d.dst]! := by
  unfold potentialOK at h
  split at h
  · simp at h
  · dsimp only [Id.run] at h
    split at h
    · simp at h
    · rename_i hg h1
      simp at h1
      exact ⟨h1.1.2, h1.2⟩

theorem checkWalk (c : Case) (i : Nat) (h : potentialOK c i = true)
    {u v : Nat} (p : UWalk (tail c) (head c) u v) :
    (c.pot[i]!)[v]! ≤ (c.pot[i]!)[u]! + p.marks (w c) := by
  induction p with
  | nil => simp [UWalk.marks]
  | forward e p ih =>
    have z := (okEdges c i e h).2
    simp only [tail, head, w, UWalk.marks] at *
    omega
  | backward e p ih =>
    have z := (okEdges c i e h).1
    simp only [tail, head, w, UWalk.marks] at *
    omega

private theorem lemMark {V E : Type} {u v : V} {t h : E → V}
    (ell : E → Nat) (p : UWalk t h u v) :
    p.length (fun e => (ell e : Int)) = (p.marks ell : Int) := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [UWalk.length, UWalk.marks, ih]
  | backward e p ih => simp [UWalk.length, UWalk.marks, ih]

theorem distBound (c : Case) (i : Nat) (h : potentialOK c i = true)
    (p : UWalk (tail c) (head c) c.demands[i]!.src c.demands[i]!.dst) :
    (c.demands[i]!.lower : ℝ) ≤ ∑ e, (w c e : ℝ) * (p.edgeUsage e : ℝ) := by
  have a := checkWalk c i h p
  have b := okEnds c i h
  dsimp at b
  have hd : c.demands[i]!.lower ≤ p.marks (w c) := by omega
  have he := p.length_eq_real_usage (fun e => (w c e : Int))
  rw [lemMark] at he
  exact (show (c.demands[i]!.lower : ℝ) ≤ (p.marks (w c) : ℝ) by exact_mod_cast hd).trans (by simpa using he.le)

theorem allRouter (c : Case) (q h : Nat) (hcert : metricOK c q h = true)
    (hQ : (∑ e : Fin c.edges.size, w c e) = q)
    (hH : (∑ i : Fin c.demands.size, c.demands[i.val]!.lower) = h)
    (P : Fin c.demands.size → Type) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk (tail c) (head c) c.demands[i.val]!.src c.demands[i.val]!.dst)
    (flow : ∀ i, P i → ℝ) (r : ℝ)
    (hf : ∀ i p, 0 ≤ flow i p)
    (hd : ∀ i, r ≤ ∑ p, flow i p)
    (hc : ∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1) :
    r * (h : ℝ) ≤ (q : ℝ) := by
  have hcheck (i : Fin c.demands.size) : potentialOK c i.val = true := by
    unfold metricOK at hcert
    simp only [Bool.and_eq_true] at hcert
    exact List.all_eq_true.mp hcert.1.1.2 i.val (List.mem_range.mpr i.isLt)
  have hv := fractional_weak_duality P flow
    (fun i p e => ((route i p).edgeUsage e : ℝ))
    (fun e => (w c e : ℝ)) (fun _ => 1)
    (fun i => (c.demands[i.val]!.lower : ℝ)) r hf
    (by intros; positivity) (by intros; positivity) (by intros; positivity) hd
    (fun i p => distBound c i.val (hcheck i) (route i p)) hc
  simpa only [mul_one, ← Nat.cast_sum, hQ, hH] using hv

#print axioms allRouter
end V2

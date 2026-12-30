import AllPairsGraph

/-! Enumeration by decreasing distance to the destination. A path is stored
without its source. The completeness proof applies to arbitrary walks. -/

namespace ThreeFans.AllPairs
open Network

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

def descend (t : Nat) : Nat → Nat → List (List Nat)
  | u, 0 => if u = t then [[]] else []
  | u, n+1 => (neighbors.getD u []).flatMap fun v =>
    if graph.level t v = n then (descend t v n).map (v :: ·) else []

def paths (i : Nat) : List (List Nat) :=
  let d := spec i
  descend d.dst d.src d.price

theorem next_site {u v : Nat} (h : port u v ∈ graph.keyList) :
    v ∈ neighbors.getD u [] := by
  have a := of_decide_eq_true (List.all_eq_true.mp adjacency _ h)
  by_cases le : u ≤ v
  · simpa [port, le] using a.2
  · have rev : v ≤ u := by omega
    simpa [port, rev] using a.1

theorem reverse_step {t u v : Nat} (ht : t < graph.sites)
    (h : port u v ∈ graph.keyList) : graph.level t u ≤ graph.level t v + 1 := by
  apply graph.step_bound prices t v u ht
  simpa [port, Nat.min_comm, Nat.max_comm] using h

theorem back_bound (t u : Nat) (vs : List Nat) (ht : t < graph.sites)
    (hz : graph.level t t = 0) (he : lastSite u vs = t)
    (hw : ∀ k ∈ hops u vs, k ∈ graph.keyList) : graph.level t u ≤ vs.length := by
  induction vs generalizing u with
  | nil => simp only [lastSite] at he; simp [he, hz]
  | cons v vs ih =>
    have a := reverse_step (u := u) (v := v) ht (hw _ (by simp [hops]))
    have b := ih v he (fun k hk => hw k (by simp [hops, hk]))
    exact Nat.le_trans a (Nat.succ_le_succ b)

theorem complete (t u : Nat) (vs : List Nat) (ht : t < graph.sites)
    (hz : graph.level t t = 0) (he : lastSite u vs = t)
    (hw : ∀ k ∈ hops u vs, k ∈ graph.keyList)
    (hd : graph.level t u = vs.length) : vs ∈ descend t u vs.length := by
  induction vs generalizing u with
  | nil => simp only [lastSite] at he; simp [descend, he]
  | cons v vs ih =>
    have hop := hw (port u v) (by simp [hops])
    have tail : ∀ k ∈ hops v vs, k ∈ graph.keyList :=
      fun k hk => hw k (by simp [hops, hk])
    have a := reverse_step ht hop
    have b := back_bound t v vs ht hz he tail
    have hn : graph.level t v = vs.length := by simp only [List.length_cons] at hd; omega
    rw [List.length_cons, descend]
    apply List.mem_flatMap.mpr
    refine ⟨v, next_site hop, ?_⟩
    rw [ite_eq_left hn]
    exact List.mem_map.mpr ⟨vs, ih v he tail hn, rfl⟩

theorem includes_shortest (i : Nat) (vs : List Nat)
    (hw : graph.legal i vs = true) (hd : vs.length = graph.price i) : vs ∈ paths i := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  have hi : i ∈ graph.ids := List.mem_range.mpr hw.1.1
  have hs := of_decide_eq_true (List.all_eq_true.mp ends_ok i hi)
  rw [demand_eq i hi] at hw
  rw [price, demand_eq i hi] at hd
  change vs ∈ descend (spec i).dst (spec i).src (spec i).price
  rw [← hd]
  exact complete _ _ _ hs.2.1 hs.2.2.2.2.2.1 hw.1.2 hw.2 (hs.2.2.2.2.1.trans hd.symm)

theorem sound (t u n : Nat) (hu : u < 27)
    (vs : List Nat) (h : vs ∈ descend t u n) :
    lastSite u vs = t ∧ (∀ k ∈ hops u vs, k ∈ graph.keyList) ∧ vs.length = n := by
  induction n generalizing u vs with
  | zero =>
    rw [descend] at h
    split at h
    · simp only [List.mem_singleton] at h
      subst vs
      simp [lastSite, hops, *]
    · simp at h
  | succ n ih =>
    rw [descend] at h
    obtain ⟨v, hv, step⟩ := List.mem_flatMap.mp h
    split at step
    · obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp step
      have a := List.all_eq_true.mp neighbor_edges u (List.mem_range.mpr hu)
      have b := of_decide_eq_true (List.all_eq_true.mp a v hv)
      obtain ⟨he, hw, hl⟩ := ih v b.1 tail htail
      simp only [lastSite, hops, List.length_cons, hl]
      refine ⟨he, ?_, trivial⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact b.2
      · exact hw k hk
    · simp at step

def pathTest (i : Nat) : Bool :=
  let ps := paths i
  decide (ps.Nodup ∧ 0 < ps.length ∧ ps.length ≤ 12 ∧ (2*scale) % ps.length = 0)

end ThreeFans.AllPairs

import Endpoints

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# No spurious endpoints

A pair of opposite coordinates in a four-term relation must be equal when
all other coordinates in that block vanish. This proves extremality on the
active rows. The new tight row shows that the feasible endpoint cannot move
any farther in that direction.
-/
namespace NineSites.Supplement.Fan
open Finset NineSites.Topo NineSites.Cone NineSites.Met

theorem starts (p : J × J) (hp : p ∈ edges) : X p.1 = 0 ∧ X p.2 = 0 := by
  have h : edges.all (fun e => ev point (enc e.1) == 0 && ev point (enc e.2) == 0)
      = true := by decide +kernel
  have hz := List.all_eq_true.mp h p hp
  rw [Bool.and_eq_true] at hz
  obtain ⟨h1, h2⟩ := hz
  rw [X, ← ev_enc, ← ev_enc, beq_iff_eq.mp h1, beq_iff_eq.mp h2]
  simp

def Sparse (p : J × J) (v : J → ℝ) : Prop :=
  ∀ j ∈ labels, j ≠ p.1 → j ≠ p.2 → v j = 0

theorem sameValue {v : J → ℝ} {p : J × J} (hv : v ∈ En 9)
    (hp : p ∈ edges) (hs : Sparse p v) : v p.1 = v p.2 := by
  rcases List.mem_append.mp hp with hs1 | hf
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs1
    rfl
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp hf
  have h := relations hv f hf
  have hall : groups.all (fun g => decide g.labels.Nodup) = true := by decide +kernel
  have nd := of_decide_eq_true (List.all_eq_true.mp hall f hf)
  simp only [Four.labels, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at nd
  have hmem : ∀ q ∈ f.labels, q ∈ labels := by
    intro q hq
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨f, hf, hq⟩))
  have ha : f.a ∈ labels := hmem f.a (by simp [Four.labels])
  have hb : f.b ∈ labels := hmem f.b (by simp [Four.labels])
  have hc : f.c ∈ labels := hmem f.c (by simp [Four.labels])
  have hd : f.d ∈ labels := hmem f.d (by simp [Four.labels])
  unfold Four.relation at h
  simp only [Four.edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [hs _ hb (by simp only; grind) (by simp only; grind),
      hs _ hd (by simp only; grind) (by simp only; grind)] using h
  · simpa [hs _ hb (by simp only; grind) (by simp only; grind),
      hs _ hc (by simp only; grind) (by simp only; grind)] using h
  · simpa [hs _ ha (by simp only; grind) (by simp only; grind),
      hs _ hd (by simp only; grind) (by simp only; grind)] using h
  · simpa [hs _ ha (by simp only; grind) (by simp only; grind),
      hs _ hc (by simp only; grind) (by simp only; grind)] using h

theorem tangent {v : J → ℝ} {p : J × J} (hv : v ∈ En 9) (hn : ∀ j, 0 ≤ v j)
    (hp : p ∈ edges) (hs : Sparse p v) (hpos : 0 < v p.1) :
    Cone.Ray (En 9) (zset univ X) v := by
  refine ⟨hv, fun j _ => hn j, ⟨p.1, mem_zset.mpr ⟨mem_univ _, (starts p hp).1⟩, hpos.ne'⟩, ?_⟩
  intro y hy hzero
  have sy : Sparse p y := by
    intro j hj h1 h2
    apply hzero j _ (hs j hj h1 h2)
    rw [faceLabels, List.mem_toFinset]
    exact hj
  refine ⟨y p.1 / v p.1, fun j hj => ?_⟩
  rw [faceLabels, List.mem_toFinset] at hj
  by_cases ha : j = p.1
  · rw [ha, div_mul_cancel₀ _ hpos.ne']
  by_cases hb : j = p.2
  · rw [hb, ← sameValue hv hp hs, ← sameValue hy hp sy, div_mul_cancel₀ _ hpos.ne']
  · rw [sy j hj ha hb, hs j hj ha hb, mul_zero]

theorem reaches {v : J → ℝ} (ht : Cone.Ray (En 9) (zset univ X) v)
    (hn : ∀ j, 0 ≤ v j) (hb : ∃ j, 0 < X j ∧ v j = 0) :
    Cone.Ray (En 9) univ v ∧ Nbr (En 9) univ X v := by
  obtain ⟨m, hv, he, _⟩ := extreme.pivot ht
  obtain ⟨j, hj, hj'⟩ := hb
  have hm : m ≤ 0 := by
    have h := hv.nonneg j (mem_univ _)
    simp only [hj', zero_sub, neg_nonneg] at h
    by_contra! hp
    exact (mul_pos hp hj).not_ge h
  have hm' : 0 ≤ m := by
    obtain ⟨k, hk, hne⟩ := (hv.tangent extreme he.symm).ne
    have h := (mem_zset.mp hk).2
    have hp := lt_of_le_of_ne (extreme.nonneg k (mem_univ _)) hne.symm
    by_contra! hn'
    exact (lt_of_lt_of_le (mul_neg_of_neg_of_pos hn' hp) (hn k)).ne (sub_eq_zero.mp h).symm
  have eq : (fun j => v j - m * X j) = v := by
    funext k
    simp [le_antisymm hm hm']
  change Cone.Ray (En 9) univ (fun j => v j - m * X j) at hv
  change Nbr (En 9) univ X (fun j => v j - m * X j) at he
  rw [eq] at hv he
  exact ⟨hv, he⟩

abbrev End.slacks (e : End) := vecOf 9 e.value

theorem actual (e : End) (he : e ∈ endpoints) :
    Cone.Ray (En 9) univ e.slacks ∧ Nbr (En 9) univ X e.slacks ∧
    Sparse e.pair e.slacks ∧ Positive e.slacks e.pair := by
  have hp : e.pair ∈ edges := by rw [matching]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have h := List.all_eq_true.mp allValid e he
  simp only [End.valid, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_iff,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hpt⟩, h1⟩, h2⟩, hrest⟩, hstop⟩ := h
  have hw : ∀ j : J, 0 ≤ vecOf 9 e.value j := by
    unfold isPoint at hpt
    rw [Bool.and_eq_true] at hpt
    intro j
    rw [← ev_enc, ← codeOf_row]
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hpt.2 _ (codeOf_mem j))
  have hs : Sparse e.pair (vecOf 9 e.value) := by
    intro q hq ha hb
    rw [← ev_enc, (hrest q hq).resolve_left (not_or.mpr ⟨ha, hb⟩), Int.cast_zero]
  have hpos : Positive (vecOf 9 e.value) e.pair := by
    unfold Positive
    rw [← ev_enc, ← ev_enc]
    exact_mod_cast And.intro h1 h2
  have ht := tangent (vecOf_mem 9 e.value) hw hp hs hpos.1
  have hb : ∃ j, 0 < X j ∧ vecOf 9 e.value j = 0 := by
    obtain ⟨c, hc, h3, h4⟩ := hstop
    obtain ⟨q, rfl⟩ := exists_code hc
    refine ⟨q, ?_, ?_⟩
    · rw [X, ← ev_enc, ← codeOf_row]
      exact_mod_cast h3
    · rw [← ev_enc, ← codeOf_row, h4, Int.cast_zero]
  obtain ⟨hR, hN⟩ := reaches ht hw hb
  exact ⟨hR, hN, hs, hpos⟩

#print axioms actual
end NineSites.Supplement.Fan

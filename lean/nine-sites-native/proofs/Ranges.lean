import NineSites.Assembly

set_option autoImplicit false
set_option maxHeartbeats 900000

/-!
# Coverage by consecutive half-open intervals

The small object here is a list of endpoints. The checks on the large
datasets can run independently in each interval.
-/
namespace NineSites.Batches

abbrev Block := Nat × Nat

def covers : Nat → Nat → List Block → Bool
  | a, z, [] => a == z
  | a, z, (lo, hi) :: rs => a == lo && decide (lo < hi) && covers hi z rs

theorem covers_mem {a z : Nat} {rs : List Block} (hc : covers a z rs = true)
    {i : Nat} (ha : a ≤ i) (hz : i < z) : ∃ r ∈ rs, r.1 ≤ i ∧ i < r.2 := by
  induction rs generalizing a with
  | nil => simp [covers] at hc; omega
  | cons r rs ih =>
    obtain ⟨lo, hi⟩ := r
    simp only [covers, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨rfl, _⟩, h⟩
    by_cases h' : i < hi
    · exact ⟨_, List.mem_cons_self, ha, h'⟩
    obtain ⟨b, hb, hb'⟩ := ih h (by omega)
    exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

def inBlock (r : Block) (ok : ℕ → Bool) :=
  (List.range' r.1 (r.2 - r.1)).all ok

theorem inBlock_spec {r : Block} {ok : ℕ → Bool} (h : inBlock r ok = true)
    {i : Nat} (ha : r.1 ≤ i) (hb : i < r.2) : ok i = true := by
  apply List.all_eq_true.mp h i
  rw [List.mem_range'_1]
  omega

theorem allBlocks {rs : List Block} {ok : ℕ → Bool} {n : ℕ}
    (hc : covers 0 n rs = true) (h : (rs.all fun r => inBlock r ok) = true)
    {i : ℕ} (hi : i < n) : ok i = true := by
  obtain ⟨r, hr, ha, hb⟩ := covers_mem hc (Nat.zero_le i) hi
  exact inBlock_spec (List.all_eq_true.mp h r hr) ha hb

open NineSites.Topo

/-- Copying the array of facets entry by entry does not change it. -/
def copied (F : Array Mask) : Array Mask :=
  (F.map fun m => #[m.a, m.b, m.c]).map fun w => ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0⟩

theorem copied_eq (F : Array Mask) : copied F = F := by
  unfold copied
  rw [Array.map_map]
  have key : ((fun w : Array UInt64 => (⟨w.getD 0 0, w.getD 1 0, w.getD 2 0⟩ : Mask)) ∘
      (fun m : Mask => #[m.a, m.b, m.c])) = id := by
    funext m
    rcases m with ⟨a,b,c⟩
    rfl
  rw [key, Array.map_id]

def testPart (x : Array Int) (F : Array Mask) (r : Block) : Bool :=
  partsOk (rowVecs (tightRows x)) (r.2 - r.1) ((copied F).toList.drop r.1)

theorem part_spec {x : Array Int} {F : Array Mask} {r : Block}
    (h : testPart x F r = true) {i : Nat} (hi : i < F.size)
    (ha : r.1 ≤ i) (hb : i < r.2) : partOk x F i = true := by
  rw [testPart, copied_eq] at h
  have ht := partsOk_spec _ _ h (i - r.1) (by omega)
    (by rw [List.length_drop, Array.length_toList]; omega)
  have hget : (F.toList.drop r.1).getD (i - r.1) default = F.getD i default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le ha,
        Array.getD_eq_getD_getElem?, Array.getElem?_toList]
  rw [hget, List.drop_drop, show r.1 + (i - r.1 + 1) = i + 1 by omega] at ht
  exact ht

theorem allParts {x : Array Int} {F : Array Mask} {rs : List Block}
    (hc : covers 0 F.size rs = true)
    (h : rs.all (testPart x F) = true) : ∀ i < F.size, partOk x F i = true := by
  intro i hi
  obtain ⟨r, hr, ha, hb⟩ := covers_mem hc (Nat.zero_le i) hi
  exact part_spec (List.all_eq_true.mp h r hr) hi ha hb

end NineSites.Batches

import Mixed
import JobPlan
import EraseCPU
import PriceCPU

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 950000
namespace NineSites.Replay
open Topo Checker Supplement Batches

def HasVisit (d : Data) (i : Nat) : Prop :=
  ∃ cfg f l g r, visitEither cfg d f (d.getD i #[]) l g = some r

theorem special_visits {d : Data} {is : List Nat} {rec : Bool}
    (h : special d is rec = true) (i : Nat) (hi : i ∈ is) : HasVisit d i := by
  simp only [special, allPar_eq, List.all_eq_true] at h
  have hi' := h i hi
  let find := (Atlas.build d).find d
  let aut := symmetries (d.getD i #[])
  cases rec with
  | false => exact ⟨.original,find,0,aut,Option.isSome_iff_exists.mp hi'⟩
  | true => exact ⟨.nested config,find,0,aut,Option.isSome_iff_exists.mp hi'⟩

theorem range_ok : Batches.covers 0 1056368 balancedBlocks = true := by decide +kernel

theorem skip_ok :
    (skipRows.filter fun i => !removedIds.contains i) == hardRows := by decide +kernel

theorem all_visits {d : Data} (h : regular d balancedBlocks skipRows = true)
    (h1 : special d standard false = true)
    (h2 : special d slow true = true)
    (h3 : special d [189] true = true)
    (h4 : special d [226] true = true)
    (i : Nat) (hi : i < 1056368) (hne : i ∉ removedIds) : HasVisit d i := by
  by_cases hk : i ∈ skipRows
  · have hh : i ∈ hardRows := by
      rw [← beq_iff_eq.mp skip_ok, List.mem_filter]
      exact ⟨hk, by simpa using hne⟩
    by_cases a : i = 189
    · exact special_visits h3 i (by simp [a])
    by_cases b : i = 226
    · exact special_visits h4 i (by simp [b])
    by_cases c : i ∈ slow
    · exact special_visits h2 i c
    exact special_visits h1 i (by simp [standard, hh, a, b, c])
  · simp only [regular, allPar_eq] at h
    have h' := allBlocks (ok := normalAt d (Atlas.build d) skipRows) range_ok h hi
    have hm : skipRows.contains i = false := by simpa using hk
    unfold normalAt at h'
    rw [hm, Bool.false_or] at h'
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h'
    exact ⟨.original,(Atlas.build d).find d,1000000,[],r,hr⟩

theorem phase {d : Data} {b : ByteArray} (h : checkPoints d b = true)
    (i : Nat) (hi : i < 1056368) :
    ∃ find, pointOk (price b) 7254925 find (d.getD i #[]) = true := by
  simp only [checkPoints, allPar_eq, Bool.and_eq_true, List.all_eq_true] at h
  let r : Block := (0+i/1200*1200,min 1056368 (0+(i/1200+1)*1200))
  have hr : r ∈ sections 0 1056368 1200 :=
    List.mem_map.mpr ⟨i/1200,List.mem_range.mpr (by omega),rfl⟩
  exact ⟨(Index.build b 7254925).find b, Batches.inBlock_spec (h.2 r hr)
    (show r.1 ≤ i by dsimp [r]; omega) (show i < r.2 by dsimp [r]; omega)⟩

theorem pay_valid (D : Table) (p : Option Pay.Offer) (h : Pay.valid D p = true) :
    D ∈ Certified := by
  cases p with
  | none => contradiction
  | some p =>
    cases p with
    | inl c => exact Or.inl ⟨findFlow, c, h⟩
    | inr c => exact Or.inr ⟨c, h⟩

theorem region_paid {b : ByteArray} {lo hi : Nat} {raw : ByteArray} {g s : String}
    (h : Pay.region b lo hi raw g s = true) (i : Nat) (hl : lo ≤ i) (hh : i < hi) :
    price b i ∈ Certified := by
  simp only [Pay.region, allPar_eq, List.all_eq_true] at h
  let j := (i-lo)/1700
  let r : Block := (lo+j*1700,min hi (lo+(j+1)*1700))
  have hr : r ∈ sections lo hi 1700 :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by dsimp [j]; omega), rfl⟩
  exact pay_valid _ _ (Batches.inBlock_spec (h r hr)
    (show r.1 ≤ i by dsimp [r,j]; omega) (show i < r.2 by dsimp [r,j]; omega))

def removalWork (w : Nat → Erase.Part) : RemovalWork :=
  ⟨fun u => (w u).copies, fun u => (w u).facets, fun u => (w u).witness⟩

theorem block_eq (x : Array Int) (F : Array Mask) :
    Erase.block x F.toList = testPart x F := by
  funext r
  simp only [Erase.block, testPart, copied_eq]

theorem deletion_eq (d : Data) (w : Nat → Erase.Part) (rs : List Erase.Step) :
    Erase.test d w rs = deletion d (removalWork w) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨u,n,bs⟩ := r
    rw [Erase.test, deletion]
    rw [ih]
    change ((_ && _) && (_ && allPar bs _) && _) = _
    rw [allPar_eq, block_eq, ← Bool.and_assoc]
    rfl

set_option maxHeartbeats 16000000 in
theorem partitions_ok : partitions Erase.steps = true := by decide +kernel

theorem deletion_ok {d : Data} {t : Nat → String}
    (h : Erase.test d (Erase.pieces d t) Erase.steps = true) :
    ∃ Ls, Removed d [191,190,11,10,9,2,3,1,0] Ls := by
  rw [deletion_eq] at h
  exact removed partitions_ok h


theorem complete_from_checks {d : Data} {b : ByteArray} {t : Nat → String}
    (hb : bindInput d (price b) = true)
    (hr : regular d balancedBlocks skipRows = true)
    (hq : special d standard false = true)
    (hh : special d slow true = true)
    (ha : special d [189] true = true)
    (hc : special d [226] true = true)
    (hd : Erase.test d (Erase.pieces d t) Erase.steps = true)
    (hp : checkPoints d b = true)
    (ht : ∀ i < 7254923, price b i ∈ Certified) :
    Completeness Certified := by
  simp only [bindInput, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hs,hl⟩,hf⟩,h0⟩,h1⟩ := hb
  have h : Combined d (price b) := by
    refine ⟨hs,hl,hf,h0,h1,deletion_ok hd,?_,?_,ht⟩
    · intro i hi hne
      exact all_visits hr hq hh ha hc i (lt_trans hi (by decide : addedPoint < 1056368)) hne
    · intro i hi
      exact phase hp i (lt_trans hi (by decide : addedPoint < 1056368))
  exact h.completeWith extracted.1

#print axioms skip_ok
#print axioms partitions_ok
#print axioms complete_from_checks
end NineSites.Replay

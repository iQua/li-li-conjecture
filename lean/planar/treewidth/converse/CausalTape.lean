import TensorBudget

namespace WidthTwoV2.CausalTape

open WidthTwoV2.TensorBudget
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {K X I V : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [FiniteDimensional K X] [Fintype I] [DecidableEq I] [DecidableEq V]

/-- All coefficient rows whose tensors with the chosen vertex subspace
    are already present in the global transcript. -/
def captured (W : Submodule K (I → X)) (U : Submodule K X) : Submodule K (I → K) where
  carrier := {h | ∀ u∈U, slot h u ∈ W}
  add_mem' {a b} ha hb u hu := by
    have he : slot (a+b) u = slot a u + slot b u := by
      ext i
      exact add_smul (a i) (b i) u
    rw [he]
    exact W.add_mem (ha u hu) (hb u hu)
  zero_mem' u _ := by
    have e : slot (0 : I→K) u = 0 := by ext i; simp [slot]
    rw [e]
    exact W.zero_mem
  smul_mem' r h hh u hu := by
    have e : slot (r • h) u = r • slot h u := by
      ext i
      exact mul_smul r (h i) u
    rw [e]
    exact W.smul_mem r (hh u hu)

theorem captured_iff (W : Submodule K (I → X)) (U : Submodule K X) (h : I → K) :
    h ∈ captured W U ↔ slice h U ≤ W := by
  constructor
  · intro h₁ x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact h₁ u hu
  · intro h₁ u hu
    exact h₁ ⟨u,hu,rfl⟩

theorem captured_mono {W Z : Submodule K (I → X)} (U : Submodule K X) (hle : W ≤ Z) :
    captured W U ≤ captured Z U := fun _ hh u hu => hle (hh u hu)

abbrev Local (K V I : Type*) [Field K] := V → Submodule K (I → K)

def receive (state : Local K V I) (e : Send K V I) : Local K V I :=
  fun v => if v=e.dst then state v ⊔ Submodule.span K {e.row} else state v

inductive Run (U : V → Submodule K X) (N : Nat) :
    Local K V I → List (Send K V I) → Local K V I → Prop
  | stop : Run U N l [] l
  | send : e.row ∈ l e.src → Subspaces.distance N (U e.src) (U e.dst) ≤ e.price →
      Run U N (receive l e) es z → Run U N l (e::es) z

-- Lift one ordinary row-span causal execution to V2's global tensor space.
theorem lift_run (U : V → Submodule K X) (N : Nat)
    {l z : Local K V I} {ops : List (Send K V I)} (run : Run U N l ops z) :
    ∀ W : Submodule K (I → X), (∀ v, l v ≤ captured W (U v)) →
      ∃ Z : Submodule K (I → X),
        Tape U N W ops Z ∧ W ≤ Z ∧ ∀ v, z v ≤ captured Z (U v) := by
  induction run with
  | stop =>
      intro W h
      exact ⟨W,.done,le_rfl,h⟩
  | send haveRow priceOK later ih =>
      intro W h
      rename_i l e es z
      have old : slice e.row (U e.src) ≤ W := (captured_iff _ _ _).1 (h e.src haveRow)
      let W' := W ⊔ slice e.row (U e.dst)
      have mono v : captured W (U v) ≤ captured W' (U v) :=
        captured_mono _ le_sup_left
      have after (v : V) : receive l e v ≤ captured W' (U v) := by
        by_cases hv : v=e.dst
        · subst v
          simp only [receive]
          refine sup_le ((h _).trans (mono _)) (Submodule.span_le.2 ?_)
          intro x hx
          have hxe : x=e.row := hx
          rw [hxe]
          exact (captured_iff _ _ _).2 le_sup_right
        · simp only [receive,ite_eq_right hv]
          exact (h _).trans (mono _)
      obtain ⟨Z,h₂,h₃,h₄⟩ := ih W' after
      exact ⟨Z,.send old priceOK h₂,le_sup_left.trans h₃,h₄⟩

def row (i : I) : I → K := fun j => if j=i then 1 else 0

def start (src : I → V) : Local K V I :=
  fun v => Submodule.span K (row '' {i | src i=v})

theorem source_mem_captured (U : V → Submodule K X) (src : I → V) (v : V) :
    start (K:=K) src v ≤ captured (bank (U ∘ src)) (U v) := by
  apply Submodule.span_le.2
  rintro h ⟨i,hi,rfl⟩
  change src i=v at hi
  intro x hx j
  by_cases hji : j=i
  · subst j
    simpa [slot,row,Function.comp_def,hi] using hx
  · simp [slot,row,hji]

theorem span_of_coordinate_slices (U : I → Submodule K X) (W : Submodule K (I → X))
    (hw : ∀ i, slice (row (K:=K) i) (U i) ≤ W) : bank U ≤ W := by
  intro z hz
  have hz' : ∀ i, z i ∈ U i := hz
  have sum : (∑ i, slot (row (K:=K) i) (z i)) = z := by
    ext j
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [slot,row]
    · intro i _ hij
      simp [slot,row,Ne.symm hij]
    · simp
  rw [← sum]
  exact W.sum_mem (fun i _ => hw i ⟨z i,hz' i,rfl⟩)

/-- The charged inequality for an actual coefficient-row causal run;
    the ending span condition is equivalent to zero-error decoding. -/
theorem priced_run (U : V → Submodule K X) (N : Nat) (hr : ∀ v, Module.finrank K (U v)=N)
    (src dst : I → V) (ops : List (Send K V I)) (z : Local K V I)
    (run : Run U N (start (K:=K) src) ops z)
    (decode : ∀ i, row (K:=K) i ∈ z (dst i)) :
    (∑ i, Subspaces.distance N (U (src i)) (U (dst i))) ≤ (ops.map Send.price).sum := by
  obtain ⟨W,hW,hmon,hcap⟩ := lift_run U N run (bank (U ∘ src)) (source_mem_captured U src)
  apply priced_of_boundary U N hr src dst ops W hW
  apply span_of_coordinate_slices
  intro i
  rw [slice,Submodule.map_sup]
  apply sup_le
  · have hs : row (K:=K) i ∈ start (K:=K) src (src i) :=
      Submodule.subset_span ⟨i,rfl,rfl⟩
    have h := (captured_iff _ _ _).1 (source_mem_captured U src (src i) hs)
    exact h.trans hmon
  · exact (captured_iff _ _ _).1 (hcap (dst i) (decode i))

#print axioms lift_run
#print axioms priced_run
end WidthTwoV2.CausalTape

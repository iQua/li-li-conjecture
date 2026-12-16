import CausalTape
import DecodeSpan
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.RingTheory.Localization.FractionRing

/-!
Changing the coefficient field leaves the actual list of sends, local states'
span relations, prices, and zero-error recovery witnesses intact. The decoder
itself need not extend; the coordinate-span characterization is what extends.
-/
namespace WidthTwoV2.ScalarExtension

open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F K I V X : Type*} [Field F] [Field K]
variable [Fintype I] [DecidableEq I] [DecidableEq V]

def mapRow (f : F →+* K) (x : I → F) : I → K := fun i => f (x i)

@[simp] theorem mapRow_zero (f : F →+* K) : mapRow (I:=I) f 0 = 0 := by
  ext i
  simp [mapRow]

@[simp] theorem mapRow_add (f : F →+* K) (x y : I → F) :
    mapRow f (x+y) = mapRow f x + mapRow f y := by
  ext i
  simp [mapRow]

@[simp] theorem mapRow_smul (f : F →+* K) (a : F) (x : I → F) :
    mapRow f (a • x) = f a • mapRow f x := by
  ext i
  simp [mapRow,smul_eq_mul]

@[simp] theorem map_basis (f : F →+* K) (i : I) :
    mapRow f (row (K:=F) i) = row (K:=K) i := by
  ext j
  by_cases h : j=i <;> simp [mapRow,row,h]

theorem span_preserved (f : F →+* K) (S : Set (I → F)) (T : Submodule K (I → K))
    (hST : ∀ a ∈ S, mapRow f a ∈ T) {x : I → F} (hx : x ∈ Submodule.span F S) :
    mapRow f x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact hST a ha
  | zero => simp
  | add a b ha hb ihA ihB => rw [mapRow_add]; exact T.add_mem ihA ihB
  | smul a b hb ih => rw [mapRow_smul]; exact T.smul_mem (f a) ih

def mapSend (f : F →+* K) (e : Send F V I) : Send K V I :=
  ⟨e.src,e.dst,mapRow f e.row,e.price⟩

def Preserves (f : F →+* K) (l : Local F V I) (m : Local K V I) : Prop :=
  ∀ v x, x ∈ l v → mapRow f x ∈ m v

theorem starts_preserve (f : F →+* K) (src : I → V) :
    Preserves f (start (K:=F) src) (start (K:=K) src) := by
  intro v a ha
  apply span_preserved f _ _ ?_ ha
  rintro _ ⟨i,hi,rfl⟩
  rw [map_basis]
  exact Submodule.subset_span ⟨i,hi,rfl⟩

theorem receive_preserves (f : F →+* K) {l : Local F V I} {m : Local K V I}
    (h : Preserves f l m) (e : Send F V I) :
    Preserves f (receive l e) (receive m (mapSend f e)) := by
  intro v x hx
  by_cases hv : v=e.dst
  · simp only [receive,mapSend,hv,ite_true] at hx ⊢
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mapRow_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (h e.dst y hy)) (Submodule.mem_sup_right ?_)
    apply span_preserved f _ _ ?_ hz
    intro a ha
    have eq : a=e.row := ha
    subst a
    exact Submodule.subset_span rfl
  · simp only [receive,mapSend,hv,ite_false] at hx ⊢
    exact h v x hx

/-- Operational causal information independent of any vertex embedding. -/
inductive CoeffRun {F V I : Type*} [Field F] [DecidableEq V] :
    Local F V I → List (Send F V I) → Local F V I → Prop
  | stop : CoeffRun l [] l
  | send : e.row ∈ l e.src → CoeffRun (receive l e) es z → CoeffRun l (e::es) z

theorem map_execution (f : F →+* K) {l z : Local F V I} {ops : List (Send F V I)}
    (h : CoeffRun l ops z) : ∀ (m : Local K V I), Preserves f l m →
      ∃ out, CoeffRun m (ops.map (mapSend f)) out ∧ Preserves f z out := by
  induction h with
  | stop => intro m hm; exact ⟨m,.stop,hm⟩
  | @send l e es z hrow _ ih =>
      intro m hm
      obtain ⟨out,ht,hp⟩ := ih (receive m (mapSend f e)) (receive_preserves f hm e)
      exact ⟨out,.send (hm e.src e.row hrow) ht,hp⟩

variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem with_prices (U : V → Submodule K X) (N : Nat)
    {l z : Local K V I} {ops : List (Send K V I)} (h : CoeffRun l ops z)
    (prices : ∀ e ∈ ops, Subspaces.distance N (U e.src) (U e.dst) ≤ e.price) :
    Run U N l ops z := by
  induction h with
  | stop => exact .stop
  | @send l e es z hrow _ ih =>
      exact .send hrow (prices _ (by simp)) (ih fun x hx => prices x (by simp [hx]))

theorem field_extension_price (f : F →+* K) (U : V → Submodule K X) (N : Nat)
    (rk : ∀ v, Module.finrank K (U v)=N) (src dst : I → V)
    (ops : List (Send F V I)) (z : Local F V I)
    (run : CoeffRun (start (K:=F) src) ops z)
    (decodes : ∀ i, row (K:=F) i ∈ z (dst i))
    (prices : ∀ e ∈ ops, Subspaces.distance N (U e.src) (U e.dst) ≤ e.price) :
    (∑ i, Subspaces.distance N (U (src i)) (U (dst i))) ≤ (ops.map Send.price).sum := by
  obtain ⟨out,h,p⟩ := map_execution f run (start (K:=K) src) (starts_preserve f src)
  have hp (e : Send K V I) (he : e ∈ ops.map (mapSend f)) :
      Subspaces.distance N (U e.src) (U e.dst) ≤ e.price := by
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp he
    exact prices old ho
  have hz (i : I) : row (K:=K) i ∈ out (dst i) := by
    simpa only [map_basis] using p (dst i) _ (decodes i)
  simpa only [List.map_map,Function.comp_def,mapSend] using
    priced_run U N rk src dst _ out (with_prices U N h hp) hz

/-- The paper's rational-function field, modeled as a fraction ring of the
    univariate polynomial ring, with no assumption on the size of F. -/
abbrev InfiniteExtension (F : Type*) [Field F] := FractionRing (Polynomial F)

noncomputable instance (F : Type*) [Field F] : Infinite (InfiniteExtension F) :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) (InfiniteExtension F))

noncomputable def baseHom (F : Type*) [Field F] : F →+* InfiniteExtension F :=
  (algebraMap (Polynomial F) (InfiniteExtension F)).comp Polynomial.C

theorem any_field_price {Y : Type*} [AddCommGroup Y] [Module (InfiniteExtension F) Y]
    [FiniteDimensional (InfiniteExtension F) Y] (U : V → Submodule (InfiniteExtension F) Y)
    (N : Nat) (rk : ∀ v, Module.finrank (InfiniteExtension F) (U v)=N)
    (src dst : I → V) (ops : List (Send F V I)) (z : Local F V I)
    (run : CoeffRun (start (K:=F) src) ops z)
    (decodes : ∀ i, row (K:=F) i ∈ z (dst i))
    (prices : ∀ e ∈ ops, Subspaces.distance N (U e.src) (U e.dst) ≤ e.price) :
    (∑ i, Subspaces.distance N (U (src i)) (U (dst i))) ≤ (ops.map Send.price).sum :=
  field_extension_price (baseHom F) U N rk src dst ops z run decodes prices

/-- Connect the row-span premise to actual zero-error observability in the
    original field, even when the recovery procedure is nonlinear. -/
theorem decoded_rows {z : Local F V I} (dst : I → V)
    (decode : ∀ i (x y : I → F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) →
      x i = y i) :
    ∀ i, row (K:=F) i ∈ z (dst i) := by
  intro i
  have h := DecodeSpan.zero_error_implies_span (z (dst i) : Set (I → F)) i (decode i)
  simpa only [Submodule.span_eq] using h

#print axioms decoded_rows
#print axioms span_preserved
#print axioms map_execution
#print axioms any_field_price
end WidthTwoV2.ScalarExtension


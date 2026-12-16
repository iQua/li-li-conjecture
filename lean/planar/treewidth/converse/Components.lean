import CodedToRouting

/-! A finite causal code can be restricted to any connected component. -/
namespace WidthTwoV2.Components

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget WidthTwoV2.ScalarExtension
open WidthTwoV2.CodedToRouting
open FractionalRouting.GraphMetric
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F : Type*} {V I : Type} [Field F] {G : SimpleGraph V}
variable [DecidableEq I] [DecidableEq V] [Fintype I]

def Locality (G : SimpleGraph V) (src : I → V) (l : Local F V I) : Prop :=
  ∀ v a, a ∈ l v → ∀ i, ¬ G.Reachable (src i) v → a i=0

theorem initially_local (src : I→V) : Locality G src (start (K:=F) src) := by
  intro v a ha i h
  let K := LinearMap.ker (LinearMap.proj i : (I→F) →ₗ[F] F)
  have hs : start (K:=F) src v ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hn : i≠j := by
      intro hi
      subst j
      apply h
      rw [show src i=v from hj]
    exact (LinearMap.mem_ker).mpr (by simp [row,hn])
  exact LinearMap.mem_ker.mp (hs ha)

theorem receive_local {src : I→V} {l : Local F V I} (h : Locality G src l)
    (s : PhysicalSend G I F) (hr : s.row ∈ l s.dart.fst) :
    Locality G src (receive l (s.tolled (fun _ => 0))) := by
  intro v a ha i hi
  by_cases hv : v=s.dart.snd
  · subst v
    simp only [receive,PhysicalSend.tolled,ite_true] at ha
    have htail : ¬ G.Reachable (src i) s.dart.fst := by
      intro r
      exact hi (r.trans s.dart.adj.reachable)
    have he : s.row i=0 := h _ _ hr i htail
    let K := LinearMap.ker (LinearMap.proj i : (I→F) →ₗ[F] F)
    have old : l s.dart.snd ≤ K := fun b hb => LinearMap.mem_ker.mpr (h _ _ hb _ hi)
    have received : Submodule.span F {s.row} ≤ K := by
      apply Submodule.span_le.mpr
      intro b hb
      have eq : b=s.row := hb
      subst b
      exact LinearMap.mem_ker.mpr he
    exact LinearMap.mem_ker.mp ((sup_le old received) ha)
  · simp only [receive,PhysicalSend.tolled,hv,ite_false] at ha
    exact h v a ha i hi

theorem run_local {src : I→V} {l z : Local F V I} {steps : List (PhysicalSend G I F)}
    (run : PhysicalRun l steps z) : Locality G src l → Locality G src z := by
  induction run with
  | stop => exact fun h => h
  | @send l ss z s hrow _ ih => exact fun h => ih (receive_local h s hrow)

theorem decoded_demands_reachable (src dst : I → V) (steps : List (PhysicalSend G I F))
    (z : Local F V I) (run : PhysicalRun (start (K:=F) src) steps z)
    (decodes : ∀ i, row (K:=F) i ∈ z (dst i)) :
    ∀ i, G.Reachable (src i) (dst i) := by
  intro i
  by_contra h
  have localEnd := run_local run (initially_local src)
  have bad := localEnd (dst i) _ (decodes i) i h
  have eq : (1:F)=0 := by simp [row] at bad
  exact one_ne_zero eq

theorem reachability_from_decoder (src dst : I → V) (steps : List (PhysicalSend G I F))
    (z : Local F V I) (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i (x y : I → F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) →
      x i = y i) :
    ∀ i, G.Reachable (src i) (dst i) :=
  decoded_demands_reachable src dst steps z run (decoded_rows dst decode)

#print axioms reachability_from_decoder
end WidthTwoV2.Components


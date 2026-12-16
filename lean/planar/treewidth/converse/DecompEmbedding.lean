import TreeDecomposition
import AllFromBanks
import GeodesicBagAdapter

namespace WidthTwoV2.Decomposition

open SimpleGraph
open WidthTwoV2.BagRoot WidthTwoV2.BinaryBanks WidthTwoV2.LiteralGluing WidthTwoV2.AllFromBanks
open FractionalRouting.GraphMetric
open Module
set_option linter.unusedSectionVars false

variable {B V : Type} [Fintype B] [Fintype V]
variable {T : SimpleGraph B} {G : SimpleGraph V}
variable {F : Type*} [Field F] [Infinite F]

namespace WidthTwo
variable (D : WidthTwo G T)

def roleFin : Role → Fin 3
  | .first => 0
  | .second => 1
  | .third => 2

theorem roleFin_surj : Function.Surjective roleFin := by
  intro i
  have hi := i.isLt
  by_cases h0 : i.val=0
  · exact ⟨.first,Fin.ext h0.symm⟩
  by_cases h1 : i.val=1
  · exact ⟨.second,Fin.ext h1.symm⟩
  exact ⟨.third,Fin.ext (by change 2=i.val; omega)⟩

noncomputable def listing (b : B) : {v : V // v ∈ D.bag b} ≃ Fin (D.bag b).card := by
  classical
  exact Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def tuple (v₀ : V) (b : B) (i : Role) : V :=
  if h : 0 < (D.bag b).card then
    ((D.listing b).symm (finOfNat h (roleFin i).val)).val
  else v₀

theorem tuple_covers (v₀ : V) (b : B) (v : V) (hv : v ∈ D.bag b) :
    ∃ i, D.tuple v₀ b i=v := by
  let k := D.listing b ⟨v,hv⟩
  have hk : k.val<3 := k.isLt.trans_le (D.bagCard b)
  obtain ⟨i,hi⟩ := roleFin_surj ⟨k.val,hk⟩
  have hi' : (roleFin i).val=k.val := congrArg Fin.val hi
  have hpos : 0 < (D.bag b).card := Nat.zero_lt_of_lt k.isLt
  refine ⟨i,?_⟩
  have hfin : finOfNat hpos (roleFin i).val = k := by rw [hi',finOfNat_fin]
  rw [tuple,dite_eq_left hpos,hfin]
  exact congrArg Subtype.val ((D.listing b).symm_apply_apply ⟨v,hv⟩)

theorem tuple_mem_of_pos (v₀ : V) (b : B) (hpos : 0 < (D.bag b).card) (i : Role) :
    D.tuple v₀ b i ∈ D.bag b := by
  rw [tuple,dite_eq_left hpos]
  exact Subtype.property _

theorem binary_self {n : Nat} (x : Fin n→Bool) : binaryDistance x x=0 := by
  simp [binaryDistance]

/-- All analogue subspaces built by the exact Appendix A construction.
    The only given intermediary is the rerooted certificate compiled from
    the actual finite tree decomposition. -/
theorem embedding_from_certificates (hc : G.Connected) (w : Link G → Nat)
    (cert : ∀ r, RootedGeometry (fun b v => v ∈ D.bag b) (distance G w) r) :
    ∃ n, ∃ U : V → Submodule F (Axis n→F),
      (∀ v, finrank F (U v)=n) ∧ ∀ u v, Subspaces.distance n (U u) (U v)=distance G w u v := by
  classical
  let r₀ := hc.nonempty.some
  let b₀ := D.home r₀
  obtain ⟨n,bits,hlocal,hroot⟩ := choose_rooted_banks _ _ cert
  have tripleExact (r : V) (b : B) (i j : Role) :
      binaryDistance (bits r (D.tuple r₀ b i)) (bits r (D.tuple r₀ b j)) =
      distance G w (D.tuple r₀ b i) (D.tuple r₀ b j) := by
    by_cases hpos : 0 < (D.bag b).card
    · exact hlocal r b _ _ (D.tuple_mem_of_pos r₀ b hpos i) (D.tuple_mem_of_pos r₀ b hpos j)
    · simp only [tuple,dite_eq_right hpos,binary_self,distance_self]
  have hWalk (a b : V) : ∃ cost ≤ distance G w a b,
      CostWalk (fun x y => ∃ c, x ∈ D.bag c ∧ y ∈ D.bag c) (distance G w) a b cost :=
    exists_cobag_cost_walk w hc _ (fun _ => .zero)
      (fun u v _ _ adj rest => .step (D.edgeBag u v adj) rest) a b
  refine ⟨n, isometric_from_banks r₀ (fun b v => v ∈ D.bag b) D.home (D.path b₀) b₀
    (distance G w) (D.tuple r₀) (D.tuple_covers r₀) (D.path_proof b₀) (D.occurrence_chain b₀)
    hWalk bits hlocal tripleExact hroot D.home_mem⟩

#print axioms embedding_from_certificates
end WidthTwo
end WidthTwoV2.Decomposition

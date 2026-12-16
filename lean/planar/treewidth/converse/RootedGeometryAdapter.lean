
import NumberedCertificate
import AllFromBanks

namespace WidthTwoV2.VertexNumbering

open SimpleGraph
open FractionalRouting.GraphMetric
open WidthTwoV2.AllFromBanks

variable {B V : Type} [Fintype V] {G : SimpleGraph V}

/-- Assemble the graph-native width-two geometry for the chosen distance root. -/
noncomputable def rooted_geometry
    (r : V) (bag : B → Finset V) (word : B → List Nat) (origin : V → B)
    (wordInj : Function.Injective word)
    (rootWord : word (origin r) = [])
    (originMem : ∀ v, v ∈ bag (origin v))
    (originLe : ∀ v b, v ∈ bag b → word (origin v) <+: word b)
    (convex : ∀ v C b, v ∈ bag b → word (origin v) <+: C →
      C <+: word b → ∃ c, word c = C ∧ v ∈ bag c)
    (edgeBag : ∀ a b, G.Adj a b → ∃ c, a ∈ bag c ∧ b ∈ bag c)
    (bagCard : ∀ b, (bag b).card ≤ 3)
    (hconn : G.Connected) (w : Link G → Nat) :
    RootedGeometry (fun b v => v ∈ bag b) (distance G (fun l => 2 * w l)) r := by
  classical
  let h := numbered_certificate r bag word origin wordInj rootWord
    originMem originLe convex edgeBag bagCard hconn w
  let e := Classical.choose h
  let hs := Classical.choose_spec h
  let c := Classical.choose hs
  have hcases := Classical.choose_spec hs
  exact ⟨c,e,word,hcases.1,hcases.2.1,hcases.2.2⟩

end WidthTwoV2.VertexNumbering

#print axioms WidthTwoV2.VertexNumbering.rooted_geometry


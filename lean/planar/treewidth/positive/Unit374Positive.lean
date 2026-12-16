import UnitPriceProof
import UnitSignedCertificate
import UnitStrict
import UnitWidthLiftExact

namespace ThreeFansUnit.Bipartite374

theorem certificate_width : PlanarV2.WidthExactlyThree supply :=
  actualLinks_width_exactly_three

theorem causal_signed_gap {F : Type} [Lean.Grind.Field F] (x : Nat → F) (i : Nat) (hi : i < 60) :
    runSigned data signed x (data.program (data.outputs+i)).stage (data.outputs+i) = x i :=
  all_fields_decode x i hi

theorem paid_routing_upper {W : Type} (L : Amounts W) (ps : List (Shipment W))
    (r u : W) (h : L.feasible data ps r u) :
    L.le (L.copies 456 r) (L.copies 454 u) :=
  L.routing_bound data prices ps r u h

theorem finite_strict_gap {W : Type} (L : Amounts W) (bit : W)
    (positive : ∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit)) (ps : List (Shipment W)) :
    ¬ L.feasible data ps (L.copies 2044 bit) (L.copies 2053 bit) :=
  no_fractional_routing data prices (by decide +kernel) L bit positive ps

theorem schedule_rounds (b i : Nat) (hb : b < 2044) (hl : data.inputs ≤ i) (hh : i < data.outputs) :
    1 ≤ timeAt data b i ∧ timeAt data b i ≤ 2053 :=
  within_rounds data code 2044 b i hb hl hh

theorem width_three_all_fields :
    PlanarV2.WidthExactlyThree supply ∧
    (∀ {F : Type} [Lean.Grind.Field F] (x : Nat → F) (i : Nat), i < 60 →
      runSigned data signed x (data.program (data.outputs+i)).stage (data.outputs+i)=x i) ∧
    (∀ {W : Type} (L : Amounts W) (bit : W),
      (∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit)) → ∀ ps,
      ¬ L.feasible data ps (L.copies 2044 bit) (L.copies 2053 bit)) :=
  ⟨certificate_width,causal_signed_gap,finite_strict_gap⟩

#print axioms width_three_all_fields
#print axioms paid_routing_upper
#print axioms schedule_rounds
end ThreeFansUnit.Bipartite374

import Routing17
import Cut17

namespace SeventeenKernel

open Seventeen Seventeen.Routing Seventeen.Gates Seventeen.Pipeline

/-- For a common per-session rate a/b, the upper bound holds for every
ordered additive system of nonnegative weights. A matching packing can
be scaled by any unit amount. -/
def ExactFractionalRouting (a b : Nat) : Prop :=
  ∀ (W : Type) (L : Amounts W),
    (∀ (ps : List (Shipment W)) (r u : W),
      (∀ k, L.le r (L.delivered ps k)) →
      (∀ e, L.le (L.load ps e) (L.copies (capacity e) u)) →
      L.le (L.copies b r) (L.copies a u)) ∧
    (∀ u, ∃ ps : List (Shipment W), (∀ k, L.delivered ps k = L.copies a u) ∧
      (∀ e, L.load ps e = L.copies (capacity e) (L.copies b u)))

theorem exact_fractional_routing : ExactFractionalRouting 49 51 :=
  fun _ L => ⟨L.fractional_upper, L.fractional_attained⟩

/-- A shared denominator t clears the fractions in a rational path flow. -/
theorem strict_comparison (n t : Nat) (ht : 0 < t) (h : Routable n t) :
    690 * n < 663 * t := by
  have := Routing.upper h
  omega

theorem linear_form (x y : Batch) (m : Nat) :
    value (fun k j => x k j ^^ y k j) m = (value x m ^^ value y m) := by
  unfold value partialValue
  induction positions.filter (fun p => m.testBit (offset p)) with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem linear_send (B : Nat) (x y : Messages Bool (3 * B)) (w : Lane)
    (j : Fin (duration B)) :
    (code B).send (fun k a => x k a ^^ y k a) w j =
      ((code B).send x w j ^^ (code B).send y w j) := by
  simp only [code, signal]
  cases active w j with
  | none => rfl
  | some z => exact linear_form (batch x z.1) (batch y z.1) _

/-- Every XOR reads only local source bits or incident earlier transmissions.
Each lane has at most one scheduled bit in a round. -/
def BinaryXorPipeline : Prop :=
  (∀ (B : Nat) (x y : Messages Bool (3 * B)) w j,
    (code B).send (fun k a => x k a ^^ y k a) w j =
      ((code B).send x w j ^^ (code B).send y w j)) ∧
  (∀ (B : Nat) (w : Lane) (a b : Fin B) (i j : Bit),
    launch a w i = launch b w j → a = b ∧ i = j) ∧
  (∀ (B : Nat) (b : Fin B) (u w : Lane), head u = tail w →
    ∀ i j, (launch b u i).val < (launch b w j).val) ∧
  (∀ w i, atSite (tail w) (row w) i) ∧
  (∀ (B : Nat) (x : Messages Bool (3 * B)) (b : Fin B) w i,
    (code B).send x w (launch b w i) = combine (observation x b) (row w) i) ∧
  (∀ k i, atSite (demand k).2 (decoder k) i) ∧
  (∀ (B : Nat) (x : Messages Bool (3 * B)) (b : Fin B) k i,
    combine (observation x b) (decoder k) i = x k (index b i))

theorem binary_xor_pipeline : BinaryXorPipeline :=
  ⟨linear_send, fun _ => exclusive, fun _ => earlier, fun w i => (send_rows w i).1,
    fun _ => encoder, fun k i => (output_rows k i).1, fun _ => recovered⟩

/-- The shared 33-link graph has 17 sites and nine independent messages
on seven ordered pairs. Its exact routing rate is 49/51. A binary code
delivers 663 bits per message in 690 rounds. The zero-error supremum over fixed
schedules and finite alphabets of size at least two is one. -/
theorem strict_binary_coding_over_routing :
    GraphInventory ∧ Subdivision.IsK33 ∧
    ExactFractionalRouting 49 51 ∧
    Routable 49 51 ∧
    (∀ n t, Routable n t → 51 * n ≤ 49 * t) ∧
    49 * 690 + 3 = 51 * 663 ∧
    (∀ n t, 0 < t → Routable n t → 690 * n < 663 * t) ∧
    BinaryXorPipeline ∧
    Nonempty (Code Bool 663 690) ∧
    (∀ B, Nonempty (Code Bool (3 * B) (3 * (B + 9)))) ∧
    (∀ p q : Nat, p < q → ∃ n t, 0 < t ∧ p*t < q*n ∧ Nonempty (Code Bool n t)) ∧
    (∀ (A : Type) (n t q : Nat), Code A n t → Alphabet A q → n ≤ t) :=
  ⟨inventory, Subdivision.k33_subdivision, exact_fractional_routing,
    attained, fun _ _ => Routing.upper, by decide, strict_comparison,
    binary_xor_pipeline, ⟨finiteCode⟩, fun B => ⟨code B⟩, approaching_one,
    fun _ _ _ _ => Cut.upper⟩

end SeventeenKernel

#print axioms SeventeenKernel.strict_binary_coding_over_routing

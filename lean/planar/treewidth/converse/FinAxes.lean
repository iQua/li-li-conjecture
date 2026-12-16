import BinaryBanks

namespace WidthTwoV2.BinaryBanks

open WidthTwoV2.Glue WidthTwoV2.BagRoot WidthTwoV2.EmbeddingCompletion
open scoped BigOperators

def axisEncode : {n : Nat} → Axes n → Axis n
  | 0, a => nomatch a
  | _+1, .inl b => (0,b)
  | _+1, .inr a => ((axisEncode a).1.succ,(axisEncode a).2)

def axisDecode : {n : Nat} → Axis n → Axes n
  | 0, a => nomatch a.1
  | _+1, (i,b) => Fin.cases (.inl b) (fun j => .inr (axisDecode (j,b))) i

theorem decode_encode : ∀ (n : Nat) (a : Axes n), axisDecode (axisEncode a) = a
  | 0, a => nomatch a
  | _+1, .inl b => rfl
  | n+1, .inr a => by
      change Sum.inr (axisDecode (axisEncode a)) = Sum.inr a
      rw [decode_encode n a]

theorem encode_decode : ∀ (n : Nat) (a : Axis n), axisEncode (axisDecode a) = a
  | 0, a => nomatch a.1
  | n+1, (i,b) => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
        have h := encode_decode n (i,b)
        change ((axisEncode (axisDecode (i,b))).1.succ,(axisEncode (axisDecode (i,b))).2) =
          (i.succ,b)
        rw [h]

def axisEquiv (n : Nat) : Axes n ≃ Axis n :=
  ⟨axisEncode,axisDecode,decode_encode n,encode_decode n⟩

theorem occupied_encode (cs : List Column) (a : Axes cs.length) (r : Role) :
    occupied cs a r = ((cs.get (axisEncode a).1).bit r == (axisEncode a).2) := by
  induction cs with
  | nil => nomatch a
  | cons c cs ih =>
      change Bool ⊕ Axes cs.length at a
      cases a with
      | inl b => rfl
      | inr a =>
          exact ih a

def triple (l : Role → Fin n→Bool) : List Column :=
  List.ofFn (fun i => ⟨l .first i,l .second i,l .third i⟩)

theorem triple_length (l : Role→Fin n→Bool) : (triple l).length=n := List.length_ofFn

def tripleEquiv (l : Role→Fin n→Bool) : Axes (triple l).length ≃ Axis n :=
  (axisEquiv _).trans ((Fin.castOrderIso (triple_length l)).toEquiv.prodCongr (Equiv.refl Bool))

theorem occupied_triple (l : Role→Fin n→Bool) (a : Axes (triple l).length) (r : Role) :
    occupied (triple l) a r = maskFrom (selected (l r)) (tripleEquiv l a) := by
  rw [occupied_encode]
  let o := axisEncode a
  have get_eq : (triple l).get o.1 = (⟨l .first (Fin.cast (triple_length l) o.1),
      l .second (Fin.cast (triple_length l) o.1),l .third (Fin.cast (triple_length l) o.1)⟩ : Column) := by
    change (List.ofFn (fun i : Fin n => (⟨l .first i,l .second i,l .third i⟩ : Column)))[o.1.val] = _
    rw [List.getElem_ofFn]
    congr
  have h_coord : tripleEquiv l a = (Fin.cast (triple_length l) o.1,o.2) := rfl
  change ((((triple l).get o.1).bit r == o.2) : Bool) = maskFrom (selected (l r)) (tripleEquiv l a)
  rw [get_eq,h_coord]
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq,selected_mask,eq_comm]
  cases r <;> rfl

theorem tally_ofFn {α : Type} (p : α→Bool) (u : Fin n→α) :
    tally p (List.ofFn u) = ∑ i, if p (u i) then 1 else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [List.ofFn_succ,tally,Fin.sum_univ_succ,ih]

theorem zip_ofFn (u v : Fin n→Bool) :
    (List.ofFn u).zip (List.ofFn v) = List.ofFn fun i => (u i,v i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.ofFn_succ,List.zip_cons_cons,ih]

theorem binaryDistance_eq_hamming (u v : Fin n→Bool) :
    binaryDistance u v = hamming (List.ofFn u) (List.ofFn v) := by
  rw [hamming,zip_ofFn,pairDistance,tally_ofFn,binaryDistance,Fintype.card_subtype,
    Finset.card_eq_sum_ones,Finset.sum_filter]
  simp

theorem triple_xy (l : Role→Fin n→Bool) :
    xyDistance (triple l) = binaryDistance (l .first) (l .second) := by
  rw [binaryDistance_eq_hamming, ← hamming_xy]
  simp [triple,List.map_ofFn,Function.comp_def]

theorem triple_xz (l : Role→Fin n→Bool) :
    xzDistance (triple l) = binaryDistance (l .first) (l .third) := by
  rw [binaryDistance_eq_hamming, ← hamming_xz]
  simp [triple,List.map_ofFn,Function.comp_def]

theorem triple_yz (l : Role→Fin n→Bool) :
    yzDistance (triple l) = binaryDistance (l .second) (l .third) := by
  rw [binaryDistance_eq_hamming, ← hamming_yz]
  simp [triple,List.map_ofFn,Function.comp_def]

theorem three_reindex (l l' : Role→Fin n→Bool)
    (hxy : binaryDistance (l .first) (l .second)=binaryDistance (l' .first) (l' .second))
    (hxz : binaryDistance (l .first) (l .third)=binaryDistance (l' .first) (l' .third))
    (hyz : binaryDistance (l .second) (l .third)=binaryDistance (l' .second) (l' .third)) :
    ∃ Q : Reindex (Axis n), ∀ r a,
      maskFrom (selected (l' r)) (Q.fwd a) = maskFrom (selected (l r)) a := by
  have h : (triple l).length = (triple l').length := (triple_length _).trans (triple_length _).symm
  obtain ⟨iso⟩ := three_column_axis_iso _ _ h
    ((triple_xy _).trans (hxy.trans (triple_xy _).symm))
    ((triple_xz _).trans (hxz.trans (triple_xz _).symm))
    ((triple_yz _).trans (hyz.trans (triple_yz _).symm))
  let Q : Reindex (Axis n) :=
    ⟨fun a => tripleEquiv l' (iso.forward ((tripleEquiv l).symm a)),
      fun a => tripleEquiv l (iso.back ((tripleEquiv l').symm a)),
      by intro a; simp [iso.leftInv],
      by intro a; simp [iso.rightInv]⟩
  refine ⟨Q,?_⟩
  intro r a
  have h₁ := iso.preserves ((tripleEquiv l).symm a) r
  rw [occupied_triple,occupied_triple,Equiv.apply_symm_apply] at h₁
  exact h₁.symm

#print axioms binaryDistance_eq_hamming
#print axioms three_reindex
end WidthTwoV2.BinaryBanks


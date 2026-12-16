import FinAxes
import BagOrder

namespace WidthTwoV2.AllFromBanks

open WidthTwoV2.Glue WidthTwoV2.BagRoot WidthTwoV2.BagOrder
open WidthTwoV2.CoordinateGlue WidthTwoV2.BinaryBanks WidthTwoV2.EmbeddingCompletion
open WidthTwoV2.LiteralGluing
open Module
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Infinite F] {B V : Type} [Fintype B] [Fintype V]
variable {n : Nat}

/-- The literal width-two gluing argument with the rooted Hamming banks
    provided by the decomposition compiler. All linear-algebra gluing,
    including existence of pair-specific minor witnesses, is discharged. -/
theorem isometric_from_banks
    (r₀ : V) (member : B→V→Prop) (home : V→B) (path : B→List (B×B)) (root : B)
    (d : V→V→Nat) (tuple : B→Role→V)
    (covers : ∀ b v, member b v → ∃ r, tuple b r=v)
    (onPath : ∀ b, Path root b (path b))
    (conn : ∀ v b, member b v → BagChain (fun a => member a v) path (home v) b)
    (walk : ∀ u v, ∃ cost ≤ d u v, CostWalk (fun x y =>
      ∃ b, member b x ∧ member b y) d u v cost)
    (bits : V→V→Fin n→Bool)
    (localExact : ∀ r b u v, member b u → member b v →
      binaryDistance (bits r u) (bits r v) = d u v)
    (tripleExact : ∀ r b i j, binaryDistance (bits r (tuple b i)) (bits r (tuple b j)) =
      d (tuple b i) (tuple b j))
    (fromRoot : ∀ r v, binaryDistance (bits r r) (bits r v)=d r v)
    (homeMem : ∀ v, member (home v) v) :
    ∃ U : V→Submodule F (Axis n→F),
      (∀ v, finrank F (U v)=n) ∧
      ∀ u v, Subspaces.distance n (U u) (U v)=d u v := by
  classical
  let idx (v : V) := selected (bits r₀ v)
  let mask (r v : V) := maskFrom (selected (bits r v))
  have hQ (r : V) (b : B) : ∃ Q : Reindex (Axis n), ∀ v, member b v → ∀ a,
      mask r v (Q.fwd a)=mask r₀ v a := by
    let L := fun i => bits r₀ (tuple b i)
    let R := fun i => bits r (tuple b i)
    have e (i j) : binaryDistance (L i) (L j) = binaryDistance (R i) (R j) :=
      (tripleExact r₀ b i j).trans (tripleExact r b i j).symm
    obtain ⟨q,hq⟩ := three_reindex L R (e .first .second) (e .first .third) (e .second .third)
    refine ⟨q,?_⟩
    intro v hv a
    obtain ⟨i,rfl⟩ := covers b v hv
    exact hq i a
  let Q (q : V×V) (b : B) := Classical.choose (hQ q.1 b)
  have comp (q : V×V) (b : B) (v : V) (hv : member b v) :
      ∀ a, mask q.1 v ((Q q b).fwd a)=mask r₀ v a :=
    Classical.choose_spec (hQ q.1 b) v hv
  let left (q : V×V) (v : V) (i : Fin n) :=
    ((Q q (home v)).rev (selected (bits q.1 v) i)).1
  have mapped (q : V×V) (v : V) (i : Fin n) :
      (Q q (home v)).fwd (idx v (left q v i)) = selected (bits q.1 v) i :=
    pullback_selected (bits r₀ v) (bits q.1 v) (Q q (home v)) (comp q _ _ (homeMem v)) i
  have same (q : V×V) : Fintype.card (Fin n)+d q.1 q.2 =
      n+binaryDistance (bits q.1 q.1) (bits q.1 q.2) := by
    simp [Fintype.card_fin,fromRoot]
  let chooseCol (q : V×V) (i : Fin (Fintype.card (Fin n)+d q.1 q.2)) :=
    selectColumns (bits q.1 q.1) (bits q.1 q.2) (left q q.1) (left q q.2) (Fin.cast (same q) i)
  have injected (q : V×V) :
      Function.Injective (fun i => transformedColumn (Q q) path home idx q.1 q.2 (chooseCol q i)) := by
    have simplify (j : Fin n ⊕ Fin n) :
        (Q q root).fwd (transformedColumn (Q q) path home idx q.1 q.2 j) =
          Sum.elim (fun i => (Q q (home q.1)).fwd (idx q.1 i))
            (fun i => (Q q (home q.2)).fwd (idx q.2 i)) j := by
      cases j with
      | inl i =>
        simp only [transformedColumn,Sum.elim_inl,links_telescope (Q q) (onPath _), (Q q root).rightInv]
      | inr i =>
        simp only [transformedColumn,Sum.elim_inr,links_telescope (Q q) (onPath _), (Q q root).rightInv]
    have h := selectColumns_inj (bits q.1 q.1) (bits q.1 q.2) (left q q.1) (left q q.2)
      (fun i => (Q q (home q.1)).fwd (idx q.1 i))
      (fun i => (Q q (home q.2)).fwd (idx q.2 i)) (mapped q q.1) (mapped q q.2)
    intro i j hij
    apply Fin.ext
    have hs := congrArg (Q q root).fwd hij
    rw [simplify,simplify] at hs
    exact congrArg (fun k : Fin (n+binaryDistance (bits q.1 q.1) (bits q.1 q.2)) => k.val) (h hs)
  obtain ⟨U,dim,hd⟩ := exists_isometric_coordinates (F:=F) member idx path home d homeMem conn
    (fun v => selected_injective (bits r₀ v))
    (by intro b u v hu hv; simpa [idx,Fintype.card_fin,coordinate_distance] using localExact r₀ b u v hu hv)
    walk (fun q v => mask q.1 v) Q comp chooseCol injected
  exact ⟨U,fun v => by simpa using dim v,fun u v => by simpa using hd u v⟩

/-- A representation of the same finite tree decomposition rerooted for each
    choice of the distance-root vertex. The relabelled certificate is purely
    graph-theoretic, with no geometric, coding, or routing premise. -/
structure RootedGeometry (member : B→V→Prop) (d : V→V→Nat) (r : V) where
  cert : BagCertificate (Fintype.card V)
  numbering : V ≃ Fin (Fintype.card V)
  bagWord : B→List Nat
  firstRoot : (numbering r).val=0
  agree : ∀ u v, cert.d (numbering u).val (numbering v).val = d u v
  membership : ∀ b u, member b u → cert.has (bagWord b) (numbering u).val

def bitsAt (w : List Bool) (same : w.length=n) (i : Fin n) :=
  w[(i : Nat)]'(by rw [same]; exact i.isLt)

theorem list_bitsAt (w : List Bool) (h : w.length=n) : List.ofFn (bitsAt w h)=w := by
  subst n
  exact List.ofFn_getElem

theorem all_false_of_size_zero (w : List Bool) (s : size w=0) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      cases a with
      | false =>
          have hs : size as=0 := by simpa [size,tally] using s
          change false :: as = false :: List.replicate as.length false
          exact congrArg (List.cons false) (ih hs)
      | true => simp [size,tally] at s

theorem hamming_from_false (w : List Bool) :
    hamming (List.replicate w.length false) w=size w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
      cases a with
      | false => simpa [hamming,size,pairDistance,tally,List.replicate_succ,List.zip] using ih
      | true => simpa [hamming,size,pairDistance,tally,List.replicate_succ,List.zip] using ih

-- The root-specific bit banks arise from the actual earlier-neighbor
-- construction, with one common dimension large enough for every root.
theorem choose_rooted_banks (member : B→V→Prop) (d : V→V→Nat)
    (cert : ∀ r, RootedGeometry member d r) :
    ∃ N : Nat, ∃ bits : V→V→Fin N→Bool,
      (∀ r b u v, member b u → member b v → binaryDistance (bits r u) (bits r v)=d u v) ∧
      (∀ r v, binaryDistance (bits r r) (bits r v)=d r v) := by
  classical
  let small (r : V) := Classical.choice ((cert r).cert.rooted_bank)
  let N := ∑ r, (small r).dim
  have less (r : V) : (small r).dim≤N :=
    Finset.single_le_sum (f:=fun j => (small j).dim)
      (fun j _ => Nat.zero_le (small j).dim) (Finset.mem_univ r)
  let word (r v : V) := ((small r).pad_to N (less r)).w ((cert r).numbering v).val
  have len (r v : V) : (word r v).length=N :=
    ((small r).pad_to N (less r)).length _ ((cert r).numbering v).isLt
  let bits (r v : V) := bitsAt (word r v) (len r v)
  have hb (r v : V) : List.ofFn (bits r v)=word r v := list_bitsAt _ _
  have hc (r v : V) : size (word r v)=d r v := by
    have h := ((small r).pad_to N (less r)).cardinal _ ((cert r).numbering v).isLt
    rw [← (cert r).firstRoot] at h
    exact h.trans ((cert r).agree r v)
  refine ⟨N,bits,?_,?_⟩
  · intro r b u v hu hv
    rw [binaryDistance_eq_hamming,hb,hb]
    have hneed : (cert r).cert.need ((cert r).numbering u).val ((cert r).numbering v).val :=
      ⟨(cert r).bagWord b,(cert r).membership b u hu,(cert r).membership b v hv⟩
    exact (((small r).pad_to N (less r)).distance _ _ ((cert r).numbering u).isLt
      ((cert r).numbering v).isLt hneed).trans ((cert r).agree u v)
  · intro r v
    rw [binaryDistance_eq_hamming,hb,hb]
    have z : size (word r r)=0 := by
      rw [hc,← (cert r).agree r r,(cert r).cert.self]
    rw [all_false_of_size_zero _ z,len r r,← len r v,hamming_from_false,hc]

#print axioms isometric_from_banks
#print axioms choose_rooted_banks
end WidthTwoV2.AllFromBanks


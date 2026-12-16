
import GeodesicBagAdapter
import BagOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

namespace WidthTwoV2.VertexNumbering

open SimpleGraph Prod.Lex
open FractionalRouting.GraphMetric
open WidthTwoV2.BagOrder

variable {B V : Type} [Fintype V] {G : SimpleGraph V}

/-- Number the vertices by bag depth; break ties with the distance root first. -/
theorem exists_numbering_by_depth (r : V) (depth : V → Nat) (hr : depth r = 0) :
    ∃ e : V ≃ Fin (Fintype.card V), (e r).val=0 ∧
      (∀ a b, (e a).val ≤ (e b).val → depth a ≤ depth b) := by
  classical
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  let z : Fin (Fintype.card V) := ⟨0,hn⟩
  let init := Fintype.equivFin V
  let i := init.trans (Equiv.swap (init r) z)
  have hi : i r = z := Equiv.swap_apply_left _ _
  let key (v : V) : Nat ×ₗ Fin (Fintype.card V) := toLex (depth v, i v)
  have ki : Function.Injective key := fun a b h =>
    i.injective (congrArg (fun k => (ofLex k).2) h)
  let _ : LinearOrder V := LinearOrder.lift' key ki
  let o : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  have hmin (v : V) : r ≤ v := by
    change key r ≤ key v
    apply Prod.Lex.toLex_le_toLex.mpr
    rw [hr,hi]
    rcases Nat.eq_zero_or_pos (depth v) with h|h
    · exact .inr ⟨h.symm,Nat.zero_le _⟩
    · exact .inl h
  refine ⟨o.toEquiv, ?_, ?_⟩
  · have hz : o r ≤ z := o.monotone (hmin (o.symm z)) |>.trans (by simp)
    exact Nat.eq_zero_of_le_zero hz
  · intro a b h
    have h' : a ≤ b := o.le_iff_le.mp h
    change key a ≤ key b at h'
    rcases (Prod.Lex.toLex_le_toLex.mp h') with h'|h'
    · exact Nat.le_of_lt h'
    · exact Nat.le_of_eq h'.1

/-- Turn rooted bag-prefix facts into the exact metric input required by the
    width-two axis construction, on the original graph's physical edges. -/
theorem numbered_certificate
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
    ∃ e : V ≃ Fin (Fintype.card V), ∃ c : BagCertificate (Fintype.card V),
      (e r).val = 0 ∧
      (∀ u v, c.d (e u).val (e v).val = distance G (fun l => 2 * w l) u v) ∧
      (∀ b v, v ∈ bag b → c.has (word b) (e v).val) := by
  classical
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨e,h0,hOrd⟩ := exists_numbering_by_depth r (fun v => (word (origin v)).length)
    (by simp [rootWord])
  let vert (x : Nat) : V := e.symm (finOfNat hn x)
  have hv (v : V) : vert (e v).val = v := by simp [vert]
  have hval (x : Nat) (hx : x<n) : (e (vert x)).val=x := by
    simp [vert,finOfNat_valid hn hx]
  have hv0 : vert 0=r := by simpa only [h0] using hv r
  let org (x : Nat) := word (origin (vert x))
  let has (l : List Nat) (x : Nat) := x < n ∧ ∃ b, word b = l ∧ vert x ∈ bag b
  let adj (x y : Nat) := x < n ∧ y < n ∧ G.Adj (vert x) (vert y)
  let d (x y : Nat) := distance G (fun l => 2 * w l) (vert x) (vert y)
  have labels {b : B} {x : Nat} (s : has (word b) x) :
      x ∈ (bag b).image (fun v => (e v).val) := by
    obtain ⟨hx,b',hb',hxb'⟩ := s
    have he : b'=b := wordInj hb'
    exact Finset.mem_image.mpr ⟨vert x,he ▸ hxb',hval x hx⟩
  let cert : BagCertificate n :=
    { has := has, origin := org, adj := adj, d := d
      root := by simpa only [org,hv0] using rootWord
      first := fun x hx => ⟨hx,origin (vert x),rfl,originMem _⟩
      origin_le := by
        rintro x _ C ⟨_,b,rfl,hb⟩
        exact originLe _ _ hb
      convex := by
        rintro x hx C D ⟨_,b,rfl,hb⟩ hp hq
        obtain ⟨c,hc,hm⟩ := convex _ C b hb hp hq
        exact ⟨hx,c,hc,hm⟩
      order := by
        intro a b hb hab
        have ha : a<n := Nat.lt_of_le_of_lt hab hb
        apply hOrd (vert a) (vert b)
        simpa only [hval a ha,hval b hb] using hab
      four := by
        rintro C a b c d ha hb hc hd hh
        have hAnc := ha
        obtain ⟨_,B,hB,_⟩ := hAnc
        subst C
        have hs : [a,b,c,d].toFinset ⊆ (bag B).image (fun v => (e v).val) := by
          intro x h
          simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl|rfl|rfl
          · exact labels ha
          · exact labels hb
          · exact labels hc
          · exact labels hd
        have h := (Finset.card_le_card hs).trans (Finset.card_image_le.trans (bagCard B))
        rw [List.toFinset_card_of_nodup hh] at h
        simp at h
      coedge := by
        rintro a b ⟨ha,hb,h⟩
        obtain ⟨c,hca,hcb⟩ := edgeBag _ _ h
        exact ⟨word c,⟨ha,c,rfl,hca⟩,⟨hb,c,rfl,hcb⟩⟩
      self := fun x => distance_self _ _
      symm := fun x y => distance_symm _ hconn _ _
      triangle := fun x y z => distance_triangle _ hconn _ _ _
      even := by
        intro x y
        change distance G (fun l => 2 * w l) (vert x) (vert y) % 2 = 0
        rw [distance_scale _ _ (hconn _ _)]
        omega
      shortest := by
        intro z hz
        let Rel (a b : Nat) := a<n ∧ b<n ∧ adj a b ∧ d 0 a + d a z = d 0 z
        change Chain Rel 0 z
        obtain ⟨p,_,hsplit⟩ := shortest_path_splits_everywhere
          (fun l => 2 * w l) hconn r (vert z)
        have aux {a b : V} (p : G.Walk a b)
            (hs : ∀ v ∈ p.support, distance G (fun l => 2 * w l) r v +
              distance G (fun l => 2 * w l) v (vert z) =
              distance G (fun l => 2 * w l) r (vert z)) :
            Chain Rel (e a).val (e b).val := by
          induction p with
          | nil => exact .empty
          | @cons a k b h p ih =>
              have h' := hs a (by simp)
              have split : d 0 (e a).val + d (e a).val z = d 0 z := by
                simpa only [d,hv,hv0] using h'
              have ha := (e a).isLt
              have hk := (e k).isLt
              have step : adj (e a).val (e k).val :=
                ⟨ha,hk,by simpa only [hv] using h⟩
              exact .next ⟨ha,hk,step,split⟩ (ih (fun v h => hs v (by simp [h])))
        have hh := aux p.val hsplit
        simpa only [h0,hval z hz] using hh }
  exact ⟨e, cert, h0, fun u v => by simp [cert,d,hv],
    fun b v h => ⟨(e v).isLt,b,rfl,by simpa only [hv] using h⟩⟩

end WidthTwoV2.VertexNumbering

#print axioms WidthTwoV2.VertexNumbering.exists_numbering_by_depth
#print axioms WidthTwoV2.VertexNumbering.numbered_certificate


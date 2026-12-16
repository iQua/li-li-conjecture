import RootPrefix

namespace WidthTwoV2.BagOrder
open WidthTwoV2.BagRoot

theorem prefix_compare {a b c : List Nat} (ha : a <+: c) (hb : b <+: c)
    (h : a.length ≤ b.length) : a <+: b := by
  apply List.prefix_iff_eq_take.2
  calc
    a = c.take a.length := List.prefix_iff_eq_take.1 ha
    _ = (c.take b.length).take a.length := by rw [List.take_take,Nat.min_eq_left h]
    _ = b.take a.length := by rw [← List.prefix_iff_eq_take.1 hb]

inductive Chain (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | empty : Chain R a a
  | next : R a b → Chain R b c → Chain R a c

theorem crosses {R : Nat → Nat → Prop} {a b : Nat} (h : Chain R a b)
    (inside : Nat → Prop) (ha : ¬inside a) (hb : inside b) :
    ∃ u v, R u v ∧ ¬inside u ∧ inside v := by
  induction h with
  | empty => exact (ha hb).elim
  | @next u v w huv _ ih =>
      by_cases hv : inside v
      · exact ⟨u,v,huv,ha,hv⟩
      · exact ih hv hb

-- A tree is represented by root-to-bag words, where prefix means ancestor.
-- Vertices are numbered parent-first by the depth of their first bag.
structure BagCertificate (n : Nat) where
  has : List Nat → Nat → Prop
  origin : Nat → List Nat
  adj : Nat → Nat → Prop
  d : Nat → Nat → Nat
  root : origin 0 = []
  first : ∀ v, v < n → has (origin v) v
  origin_le : ∀ v, v < n → ∀ C, has C v → origin v <+: C
  convex : ∀ v, v < n → ∀ C D, has D v → origin v <+: C → C <+: D → has C v
  order : ∀ a b, b < n → a ≤ b → (origin a).length ≤ (origin b).length
  four : ∀ C a b c d, has C a → has C b → has C c → has C d → ¬ [a,b,c,d].Nodup
  coedge : ∀ a b, adj a b → ∃ C, has C a ∧ has C b
  self : ∀ v, d v v = 0
  symm : ∀ v w, d v w = d w v
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  even : ∀ a b, d a b % 2 = 0
  shortest : ∀ z, z < n →
    Chain (fun u v => u<n ∧ v<n ∧ adj u v ∧ d 0 u + d u z = d 0 z) 0 z

namespace BagCertificate

variable {n : Nat} (o : BagCertificate n)

def need (a b : Nat) : Prop := ∃ C, o.has C a ∧ o.has C b

def prior (a z : Nat) : Prop := a < z ∧ o.has (o.origin z) a

theorem prior_of_need {a z : Nat} (h : a<z) (hz : z<n) (hn : o.need a z) :
    o.prior a z := by
  obtain ⟨C,ha,hC⟩ := hn
  have ha' : a<n := Nat.lt_trans h hz
  have hp₁ := o.origin_le a ha' C ha
  have hp₂ := o.origin_le z hz C hC
  exact ⟨h,o.convex a ha' (o.origin z) C ha
    (prefix_compare hp₁ hp₂ (o.order a z hz (Nat.le_of_lt h))) hp₂⟩

-- A shortest path intersects the parent separator: take the first edge
-- that enters the subtree rooted at z's origin bag.
theorem anchor_exists {z : Nat} (hz₀ : 0<z) (hz : z<n) :
    ∃ x, o.prior x z ∧ o.d 0 x + o.d x z = o.d 0 z := by
  by_cases hroot : o.origin z = []
  · refine ⟨0,⟨hz₀,?_⟩,?_⟩
    · rw [hroot,← o.root]
      exact o.first 0 (by omega)
    · simp [o.self]
  let inside := fun v => o.origin z <+: o.origin v
  have hout : ¬inside 0 := by
    intro h
    have hp : o.origin z <+: [] := by simpa [inside,o.root] using h
    exact hroot (hp.eq_of_length_le (by simp))
  have hin : inside z := List.prefix_rfl
  obtain ⟨x,y,⟨hx,hy,hxy,hgeo⟩,hxo,hyi⟩ := crosses (o.shortest z hz) inside hout hin
  obtain ⟨C,hxc,hyc⟩ := o.coedge x y hxy
  have hp_x := o.origin_le x hx C hxc
  have hp_y := o.origin_le y hy C hyc
  have hp_z : o.origin z <+: C := List.IsPrefix.trans hyi hp_y
  have hshort : (o.origin x).length < (o.origin z).length := by
    apply Nat.lt_of_not_ge
    intro hlen
    exact hxo (prefix_compare hp_z hp_x hlen)
  have hbefore : x<z := by
    apply Nat.lt_of_not_ge
    intro h
    have h' := o.order z x hx h
    omega
  exact ⟨x,⟨hbefore,o.convex x hx (o.origin z) C hxc
    (prefix_compare hp_x hp_z (Nat.le_of_lt hshort)) hp_z⟩,hgeo⟩

def Good (z : Nat) (v : Nat × Nat) : Prop :=
    o.prior v.1 z ∧ o.prior v.2 z ∧
    (v.1 = v.2 ∨ o.need v.1 v.2) ∧
    (∀ a, o.prior a z → a=v.1 ∨ a=v.2) ∧
    o.d 0 v.1 + o.d v.1 z = o.d 0 z

theorem choose_pair {z : Nat} (hz₀ : 0<z) (hz : z<n) :
    ∃ v : Nat × Nat, o.Good z v := by
  obtain ⟨x,hx,hg⟩ := o.anchor_exists hz₀ hz
  by_cases hex : ∃ y, o.prior y z ∧ y ≠ x
  · obtain ⟨y,hy,hyx⟩ := hex
    refine ⟨(x,y),hx,hy,.inr ⟨o.origin z,hx.2,hy.2⟩,?_,hg⟩
    intro a ha
    change a=x ∨ a=y
    by_cases hax : a=x
    · exact .inl hax
    by_cases hay : a=y
    · exact .inr hay
    have hza : z≠a := Nat.ne_of_gt ha.1
    have hzx : z≠x := Nat.ne_of_gt hx.1
    have hzy : z≠y := Nat.ne_of_gt hy.1
    have hd : [z,x,y,a].Nodup := by
      simp [List.nodup_cons,hza,hzx,hzy,Ne.symm hyx,Ne.symm hax,Ne.symm hay]
    exact (o.four (o.origin z) z x y a (o.first z hz) hx.2 hy.2 ha.2 hd).elim
  · refine ⟨(x,x),hx,hx,.inl rfl,?_,hg⟩
    intro a ha
    exact .inl (Classical.byContradiction (fun hn => hex ⟨a,ha,hn⟩))

theorem total_pairs (z : Nat) : ∃ v, (0<z → z<n → o.Good z v) := by
  by_cases h : 0<z ∧ z<n
  · obtain ⟨v,hv⟩ := o.choose_pair h.1 h.2
    exact ⟨v,fun _ _ => hv⟩
  · exact ⟨(0,0),fun a b => False.elim (h ⟨a,b⟩)⟩

noncomputable def toRootOrder : RootOrder n := by
  let v := fun z => Classical.choose (o.total_pairs z)
  have h (z) : 0<z → z<n → o.Good z (v z) := Classical.choose_spec (o.total_pairs z)
  refine ⟨o.d,o.need,fun z => (v z).1,fun z => (v z).2,
    o.self,o.symm,o.triangle,o.even,?_ ,?_ ,?_ ,?_⟩
  · intro z h₀ hn
    exact ⟨(h z h₀ hn).1.1,(h z h₀ hn).2.1.1⟩
  · intro z h₀ hn
    exact ((h z h₀ hn).2.2.1).imp_right Or.inl
  · intro a z ha hn hn'
    have hn₀ : 0<z := by omega
    have hh : o.need a z := hn'.elim id (fun ⟨C,hz,ha⟩ => ⟨C,ha,hz⟩)
    exact (h z hn₀ hn).2.2.2.1 a (o.prior_of_need ha hn hh)
  · intro z h₀ hn
    exact (h z h₀ hn).2.2.2.2

theorem rooted_bank : Nonempty (Bank (o.toRootOrder) n) :=
  realize_prefix o.toRootOrder n (Nat.le_refl _)

#print axioms anchor_exists
#print axioms rooted_bank
end BagCertificate
end WidthTwoV2.BagOrder

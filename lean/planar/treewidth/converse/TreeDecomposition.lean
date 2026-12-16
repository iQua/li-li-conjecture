import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import BagOrder
import LiteralGluing

namespace WidthTwoV2.Decomposition

open SimpleGraph
open WidthTwoV2.BagOrder WidthTwoV2.LiteralGluing
set_option linter.unusedSectionVars false

variable {B V : Type} [Fintype B] [Fintype V]
variable {T : SimpleGraph B} {G : SimpleGraph V}

/-- The ordinary finite tree-decomposition witness, with bags of size at most
    three; occurrence connectivity is in the actual bag tree. -/
structure WidthTwo (G : SimpleGraph V) (T : SimpleGraph B) where
  isTree : T.IsTree
  bag : B → Finset V
  covered : ∀ v, ∃ b, v ∈ bag b
  edgeBag : ∀ a b, G.Adj a b → ∃ c, a ∈ bag c ∧ b ∈ bag c
  bagCard : ∀ b, (bag b).card ≤ 3
  connectedOccurrence : ∀ v a b, v ∈ bag a → v ∈ bag b →
    ∃ p : T.Walk a b, ∀ c ∈ p.support, v ∈ bag c

namespace WidthTwo
variable (D : WidthTwo G T)

noncomputable def home (v : V) : B := Classical.choose (D.covered v)
theorem home_mem (v : V) : v ∈ D.bag (D.home v) := Classical.choose_spec (D.covered v)

/-- Proof objects contain ordinary paths in a tree, not supplied embedding
    geometry. -/
noncomputable def geod (root b : B) : T.Walk root b :=
  Classical.choose (IsTree.existsUnique_path D.isTree root b).exists

theorem geod_isPath (root b : B) : (D.geod root b).IsPath :=
  Classical.choose_spec (IsTree.existsUnique_path D.isTree root b).exists

theorem geod_length (root b : B) : (D.geod root b).length = T.dist root b := by
  obtain ⟨p,hp,hlen⟩ := Connected.exists_path_of_dist D.isTree.connected root b
  have he := ExistsUnique.unique (IsTree.existsUnique_path D.isTree root b) (D.geod_isPath root b) hp
  rwa [he]

theorem geod_root (root : B) : D.geod root root=.nil :=
  ExistsUnique.unique (IsTree.existsUnique_path D.isTree root root) (D.geod_isPath root root) (by simp)

theorem geod_adj (root : B) {a b : B} (e : T.Adj a b) :
    D.geod root b = (D.geod root a).concat e ∨
    D.geod root a = (D.geod root b).concat e.symm := by
  rcases IsTree.dist_eq_dist_add_one_of_adj D.isTree root e with h|h
  · right
    apply ExistsUnique.unique (IsTree.existsUnique_path D.isTree root a) (D.geod_isPath root a)
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_concat,D.geod_length,h]
  · left
    apply ExistsUnique.unique (IsTree.existsUnique_path D.isTree root b) (D.geod_isPath root b)
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_concat,D.geod_length,h]

noncomputable def bagIndex (b : B) : Nat := (Fintype.equivFin B b).val
theorem bagIndex_inj : Function.Injective (@bagIndex B _) :=
  fun _ _ h => (Fintype.equivFin B).injective (Fin.ext h)

noncomputable def word (root b : B) : List Nat :=
  ((D.geod root b).support.tail).map bagIndex

@[simp] theorem word_root (root : B) : D.word root root=[] := by rw [word,D.geod_root]; rfl

theorem word_inj (root : B) : Function.Injective (D.word root) := by
  intro a b h
  have k : (D.geod root a).support = (D.geod root b).support := by
    have ht := (List.map_injective_iff.mpr bagIndex_inj) h
    rw [← (D.geod root a).cons_tail_support,← (D.geod root b).cons_tail_support,ht]
  have ha : (D.geod root a).support.getLast? = some a := by
    simp [(D.geod root a).support_ne_nil,List.getLast?_eq_some_getLast]
  have hb : (D.geod root b).support.getLast? = some b := by
    simp [(D.geod root b).support_ne_nil,List.getLast?_eq_some_getLast]
  rw [k,hb] at ha
  exact Option.some.inj ha.symm

theorem word_of_concat (root : B) {a b : B} (h : T.Adj a b)
    (e : D.geod root b = (D.geod root a).concat h) :
    D.word root b = D.word root a ++ [bagIndex b] := by
  unfold word
  rw [e,Walk.support_concat,
    List.tail_append_of_ne_nil (D.geod root a).support_ne_nil,List.map_append]
  rfl

theorem word_adj (root : B) {a b : B} (h : T.Adj a b) :
    D.word root b = D.word root a ++ [bagIndex b] ∨
    D.word root a = D.word root b ++ [bagIndex a] :=
  (D.geod_adj root h).imp (D.word_of_concat root h) (D.word_of_concat root h.symm)

def backPath {a b : B} (p : T.Walk a b) : List (B×B) :=
  p.darts.map fun d => (d.snd,d.fst)

theorem backPath_proof {a b : B} (p : T.Walk a b) :
    WidthTwoV2.Glue.Path b a (backPath p) := by
  induction p with
  | nil => exact .empty
  | cons h p ih => exact .step ih

noncomputable def path (root b : B) : List (B×B) := backPath (D.geod root b).reverse

theorem path_proof (root b : B) : WidthTwoV2.Glue.Path root b (D.path root b) :=
  backPath_proof _

theorem path_of_concat (root : B) {a b : B} (h : T.Adj a b)
    (e : D.geod root b = (D.geod root a).concat h) : D.path root b = (a,b)::D.path root a := by
  unfold path
  rw [e,Walk.reverse_concat]
  rfl

theorem path_adj (root : B) {a b : B} (h : T.Adj a b) :
    D.path root b = (a,b)::D.path root a ∨ D.path root a = (b,a)::D.path root b :=
  (D.geod_adj root h).imp (D.path_of_concat root h) (D.path_of_concat root h.symm)

theorem chain_of_walk (root : B) (v : V) {a b : B} (p : T.Walk a b) :
    (∀ c ∈ p.support, v ∈ D.bag c) → BagChain (fun c => v ∈ D.bag c) (D.path root) a b := by
  induction p with
  | nil => exact fun _ => .zero
  | @cons a c b h p ih =>
      intro hs
      have head : v ∈ D.bag a := hs _ (by simp)
      have next : v ∈ D.bag c := hs _ (by simp)
      have rest := ih (fun x hx => hs x (by simp [hx]))
      rcases D.path_adj root h with ex|ex
      · exact .down head next ex rest
      · exact .up head next ex rest

theorem occurrence_chain (root : B) (v : V) (b : B) (hv : v ∈ D.bag b) :
    BagChain (fun c => v ∈ D.bag c) (D.path root) (D.home v) b := by
  obtain ⟨p,hp⟩ := D.connectedOccurrence v (D.home v) b (D.home_mem v) hv
  exact D.chain_of_walk root v p hp


theorem minWitness (root : B) (v : V) :
    ∃ n : Nat, ∃ b, v ∈ D.bag b ∧ (D.word root b).length = n :=
  ⟨(D.word root (D.home v)).length,D.home v,D.home_mem v,rfl⟩

noncomputable def firstBag (root : B) (v : V) : B := by
  classical
  exact Classical.choose (Nat.find_spec (D.minWitness root v))

theorem first_mem (root : B) (v : V) : v ∈ D.bag (D.firstBag root v) := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (D.minWitness root v))).1

theorem first_le (root : B) (v : V) (b : B) (h : v ∈ D.bag b) :
    (D.word root (D.firstBag root v)).length ≤ (D.word root b).length := by
  classical
  have eq := (Classical.choose_spec (Nat.find_spec (D.minWitness root v))).2
  change (D.word root (D.firstBag root v)).length = _ at eq
  rw [eq]
  exact Nat.find_min' (D.minWitness root v) ⟨b,h,rfl⟩

theorem first_at_root (root : B) (v : V) (h : v ∈ D.bag root) : D.firstBag root v=root := by
  have h₁ := D.first_le root v root h
  apply D.word_inj root
  rw [D.word_root] at h₁ ⊢
  simpa using h₁

theorem first_prefix (root : B) (v : V) (b : B) (h : v ∈ D.bag b) :
    D.word root (D.firstBag root v) <+: D.word root b := by
  let w := D.word root (D.firstBag root v)
  have aux {a b : B} (p : T.Walk a b) :
      (∀ c ∈ p.support, v ∈ D.bag c) → w <+: D.word root a → w <+: D.word root b := by
    induction p with
    | nil => exact fun _ h => h
    | @cons a c b e p ih =>
        intro hp ha
        have hm : v ∈ D.bag c := hp _ (by simp)
        have hc : w <+: D.word root c := by
          rcases D.word_adj root e with hd|hu
          · exact ha.trans (by rw [hd]; exact List.prefix_append _ _)
          · apply prefix_compare ha (c:=D.word root a)
              (by rw [hu]; exact List.prefix_append _ _)
            exact D.first_le root v c hm
        exact ih (fun x hx => hp x (by simp [hx])) hc
  obtain ⟨p,hp⟩ := D.connectedOccurrence v (D.firstBag root v) b (D.first_mem root v) h
  exact aux p hp List.prefix_rfl

theorem word_convex (root : B) (v : V) (c b : B) (h : v ∈ D.bag b)
    (hc : D.word root (D.firstBag root v) <+: D.word root c) (hb : D.word root c <+: D.word root b) :
    v ∈ D.bag c := by
  let inside (k : B) := D.word root c <+: D.word root k
  let first := D.firstBag root v
  by_cases h₀ : inside first
  · have eq := h₀.eq_of_length_le hc.length_le
    have ce : c=first := D.word_inj root eq
    rw [ce]
    exact D.first_mem root v
  have cross {a b : B} (p : T.Walk a b) :
      (∀ x ∈ p.support, v ∈ D.bag x) → ¬inside a → inside b →
      ∃ x y, T.Adj x y ∧ v ∈ D.bag y ∧ ¬inside x ∧ inside y := by
    induction p with
    | nil => exact fun _ ho hi => (ho hi).elim
    | @cons a k b e p ih =>
      intro hs ho hi
      by_cases hk : inside k
      · exact ⟨a,k,e,hs k (by simp),ho,hk⟩
      · exact ih (fun x hx => hs x (by simp [hx])) hk hi
  obtain ⟨p,hp⟩ := D.connectedOccurrence v first b (D.first_mem root v) h
  obtain ⟨x,y,ex,ym,xo,yi⟩ := cross p hp h₀ hb
  rcases D.word_adj root ex with down|up
  · have prefxy : D.word root x <+: D.word root y := by rw [down]; exact List.prefix_append _ _
    have gl : (D.word root x).length < (D.word root c).length := by
      by_contra! ge
      exact xo (prefix_compare yi prefxy ge)
    have yl : (D.word root y).length = (D.word root x).length+1 := by simp [down]
    have cy : c=y := D.word_inj root (yi.eq_of_length_le (by omega))
    rwa [cy]
  · exact (xo (yi.trans (by rw [up]; exact List.prefix_append _ _))).elim


-- Every prefix of a genuine rooted path word is itself a genuine bag word.
theorem prefix_realized_aux {a b : B} (p : T.Walk a b) :
    p.IsPath → ∀ C, C <+: p.support.tail.map bagIndex → ∃ c, D.word a c = C := by
  induction p using Walk.concatRec with
  | Hnil =>
      intro _ C hc
      have eq : C=[] := hc.eq_of_length_le (by simp)
      subst C
      exact ⟨_,D.word_root _⟩
  | @Hconcat a b c p e ih =>
      intro hp C hc
      have prefP : p.IsPath := (Walk.isPath_concat e).1 hp |>.1
      by_cases he : C.length ≤ (p.support.tail.map bagIndex).length
      · have pre : p.support.tail.map bagIndex <+: (p.concat e).support.tail.map bagIndex := by
          rw [Walk.support_concat,List.tail_append_of_ne_nil p.support_ne_nil,List.map_append]
          exact List.prefix_append _ _
        exact ih prefP C (prefix_compare hc pre he)
      · have heq : (D.geod a c) = p.concat e :=
          ExistsUnique.unique (IsTree.existsUnique_path D.isTree a c) (D.geod_isPath a c) hp
        use c
        unfold word
        rw [heq]
        symm
        apply hc.eq_of_length_le
        rw [Walk.support_concat,List.tail_append_of_ne_nil p.support_ne_nil,List.map_append]
        simp only [List.length_append]
        change (p.support.tail.map bagIndex).length + 1 ≤ C.length
        omega

theorem prefix_realized (root b : B) (C : List Nat) (h : C <+: D.word root b) :
    ∃ c, D.word root c=C :=
  D.prefix_realized_aux (D.geod root b) (D.geod_isPath root b) C h

theorem arbitrary_convex (root : B) (v : V) (C : List Nat) (b : B) (h : v ∈ D.bag b)
    (hc : D.word root (D.firstBag root v) <+: C) (hb : C <+: D.word root b) :
    ∃ c, D.word root c=C ∧ v ∈ D.bag c := by
  obtain ⟨c,hc'⟩ := D.prefix_realized root b C hb
  refine ⟨c,hc',D.word_convex root v c b h ?_ ?_⟩ <;> simpa only [hc']

end WidthTwo
end WidthTwoV2.Decomposition


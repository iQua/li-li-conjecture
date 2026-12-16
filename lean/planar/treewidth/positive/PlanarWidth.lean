import Std

/-!
Rooted tree decompositions and a branch-set obstruction.
The parent indices decrease strictly, so they encode a tree rooted at bag 0.
Each vertex occurs in its top bag and all paths to its other occurrences.
-/
namespace PlanarV2

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

def graphOf (n : Nat) (edges : List (Nat × Nat)) : Graph n := fun u v =>
  edges.any fun (a,b) =>
    (a == u.val && b == v.val) || (b == u.val && a == v.val)

structure Decomposition {n : Nat} (G : Graph n) where
  m : Nat
  bag : Nat → List (Fin n)
  parent : Nat → Nat
  top : Fin n → Nat
  parent_lt : ∀ {i}, 0 < i → i < m → parent i < i
  top_mem : ∀ v, top v < m ∧ v ∈ bag (top v)
  top_le : ∀ {i v}, i < m → v ∈ bag i → top v ≤ i
  up : ∀ {i v}, i < m → v ∈ bag i → i ≠ top v → v ∈ bag (parent i)
  edge : ∀ u v, G u v = true → ∃ i, i < m ∧ u ∈ bag i ∧ v ∈ bag i

def WidthLE {n : Nat} (G : Graph n) (w : Nat) : Prop :=
  ∃ T : Decomposition G, ∀ i < T.m, (T.bag i).length ≤ w + 1

def WidthExactlyThree {n : Nat} (G : Graph n) : Prop :=
  WidthLE G 3 ∧ ¬ WidthLE G 2

inductive Ancestor {n : Nat} {G : Graph n} (T : Decomposition G) (a : Nat) :
    Nat → Prop
  | refl : Ancestor T a a
  | next {i : Nat} : 0 < i → i < T.m →
      Ancestor T a (T.parent i) → Ancestor T a i

namespace Ancestor

variable {n : Nat} {G : Graph n} {T : Decomposition G}

theorem le {a b : Nat} (h : Ancestor T a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | next hp hv _ ih =>
    have ht := T.parent_lt hp hv
    omega

theorem transit {a b c : Nat} (hab : Ancestor T a b) (hbc : Ancestor T b c) :
    Ancestor T a c := by
  induction hbc with
  | refl => exact hab
  | next hp hv _ ih => exact .next hp hv ih

theorem comparable {a b i : Nat} (ha : Ancestor T a i) (hb : Ancestor T b i) :
    Ancestor T a b ∨ Ancestor T b a := by
  induction ha with
  | refl => exact Or.inr hb
  | next hp hv ha' ih =>
    cases hb with
    | refl => exact Or.inl (.next hp hv ha')
    | next _ _ hb' => exact ih hb'

theorem of_common {a b i : Nat} (ha : Ancestor T a i) (hb : Ancestor T b i)
    (hlab : a ≤ b) : Ancestor T a b := by
  rcases comparable ha hb with hab | hba
  · exact hab
  · have h := hba.le
    have eq : a = b := by omega
    subst b
    exact .refl

end Ancestor

structure Subtree {n : Nat} {G : Graph n} (T : Decomposition G)
    (S : Nat → Prop) (p : Nat) : Prop where
  mem : S p
  chain : ∀ {i}, S i → Ancestor T p i
  up : ∀ {i}, S i → i ≠ p → S (T.parent i)

namespace Subtree

variable {n : Nat} {G : Graph n} {T : Decomposition G}

theorem rise {S : Nat → Prop} {p i j : Nat} (h : Subtree T S p)
    (hi : S i) (hji : Ancestor T j i) (hpj : p ≤ j) : S j := by
  induction hji with
  | refl => exact hi
  | next hp hv prev ih =>
    have hj := prev.le
    have ht := T.parent_lt hp hv
    exact ih (h.up hi (by omega))

theorem merge_le {S R : Nat → Prop} {a b : Nat}
    (ha : Subtree T S a) (hb : Subtree T R b)
    (meet : ∃ q, S q ∧ R q) (hab : a ≤ b) : Subtree T (fun i => S i ∨ R i) a := by
  rcases meet with ⟨q, hq, hq'⟩
  have ab := Ancestor.of_common (ha.chain hq) (hb.chain hq') hab
  have bmem := ha.rise hq (hb.chain hq') hab
  refine ⟨Or.inl ha.mem, ?_, ?_⟩
  · intro i hi
    rcases hi with hi | hi
    · exact ha.chain hi
    · exact ab.transit (hb.chain hi)
  · intro i hi hne
    rcases hi with hi | hi
    · exact Or.inl (ha.up hi hne)
    · by_cases eq : i = b
      · subst i
        exact Or.inl (ha.up bmem hne)
      · exact Or.inr (hb.up hi eq)

theorem join {S R : Nat → Prop} {a b : Nat}
    (ha : Subtree T S a) (hb : Subtree T R b) (meet : ∃ q, S q ∧ R q) :
    ∃ p, Subtree T (fun i => S i ∨ R i) p := by
  by_cases hab : a ≤ b
  · exact ⟨a, merge_le ha hb meet hab⟩
  · have hba : b ≤ a := by omega
    have meet' : ∃ q, R q ∧ S q := by
      rcases meet with ⟨q, hs, hr⟩
      exact ⟨q, hr, hs⟩
    have rev := merge_le hb ha meet' hba
    refine ⟨b, ⟨Or.inr hb.mem, ?_, ?_⟩⟩
    · intro i hi
      exact rev.chain hi.symm
    · intro i hi hne
      exact (rev.up hi.symm hne).symm

end Subtree

def occurs {n : Nat} {G : Graph n} (T : Decomposition G)
    (B : List (Fin n)) (i : Nat) : Prop :=
  i < T.m ∧ ∃ v, v ∈ B ∧ v ∈ T.bag i

variable {n : Nat} {G : Graph n}

theorem vertex_subtree (T : Decomposition G) (v : Fin n) :
    Subtree T (occurs T [v]) (T.top v) := by
  have hchain : ∀ i, i < T.m → v ∈ T.bag i → Ancestor T (T.top v) i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hv hm
      by_cases eq : i = T.top v
      · rw [eq]
        exact .refl
      · have hle := T.top_le hv hm
        have hpos : 0 < i := by omega
        have hlt := T.parent_lt hpos hv
        exact .next hpos hv (ih (T.parent i) hlt (by omega) (T.up hv hm eq))
  have ht := T.top_mem v
  refine ⟨⟨ht.1, v, by simp, ht.2⟩, ?_, ?_⟩
  · rintro i ⟨hi, w, hw, hm⟩
    have eq : w = v := by simpa using hw
    subst w
    exact hchain i hi hm
  · rintro i ⟨hi, w, hw, hm⟩ hne
    have eq : w = v := by simpa using hw
    subst w
    have hle := T.top_le hi hm
    have hpos : 0 < i := by omega
    exact ⟨Nat.lt_trans (T.parent_lt hpos hi) hi, v, by simp, T.up hi hm hne⟩

inductive ConnectedBranch (G : Graph n) : List (Fin n) → Prop
  | single (v : Fin n) : ConnectedBranch G [v]
  | join {A B : List (Fin n)} {u v : Fin n} : ConnectedBranch G A → ConnectedBranch G B →
      u ∈ A → v ∈ B → G u v = true → ConnectedBranch G (A ++ B)

theorem connected_subtree (T : Decomposition G) {B : List (Fin n)}
    (hb : ConnectedBranch G B) : ∃ p, Subtree T (occurs T B) p := by
  induction hb with
  | single v => exact ⟨T.top v, vertex_subtree T v⟩
  | @join A B u v _ _ hu hv he ia ib =>
    rcases ia with ⟨a, ha⟩
    rcases ib with ⟨b, hb⟩
    rcases T.edge u v he with ⟨i, hi, hiu, hiv⟩
    rcases ha.join hb ⟨i, ⟨hi,u,hu,hiu⟩, ⟨hi,v,hv,hiv⟩⟩ with ⟨p, hp⟩
    have eq : ∀ i, occurs T (A ++ B) i ↔ (occurs T A i ∨ occurs T B i) := by
      intro j
      constructor
      · rintro ⟨hj,w,hw,hb⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact Or.inl ⟨hj,w,hw,hb⟩
        · exact Or.inr ⟨hj,w,hw,hb⟩
      · rintro (⟨hj,w,hw,hb⟩ | ⟨hj,w,hw,hb⟩)
        · exact ⟨hj,w,List.mem_append.mpr (.inl hw),hb⟩
        · exact ⟨hj,w,List.mem_append.mpr (.inr hw),hb⟩
    exact ⟨p, ⟨(eq p).mpr hp.mem,
      fun hi => hp.chain ((eq _).mp hi),
      fun hi hne => (eq _).mpr (hp.up ((eq _).mp hi) hne)⟩⟩

structure K4Minor (G : Graph n) where
  branch : Fin 4 → List (Fin n)
  connected : ∀ i, ConnectedBranch G (branch i)
  disjoint : ∀ i j, i ≠ j → ∀ x, x ∈ branch i → x ∉ branch j
  touching : ∀ i j, i ≠ j → ∃ u v, u ∈ branch i ∧ v ∈ branch j ∧ G u v = true

private theorem four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem max_top (f : Fin 4 → Nat) : ∃ p, ∀ q, f q ≤ f p := by
  let pick : Fin 4 → Fin 4 → Fin 4 := fun a b => if f a ≤ f b then b else a
  have pl (a b) : f a ≤ f (pick a b) := by
    simp only [pick]; split <;> omega
  have pr (a b) : f b ≤ f (pick a b) := by
    simp only [pick]; split <;> omega
  refine ⟨pick (pick 0 1) (pick 2 3), ?_⟩
  intro q
  rcases four_cases q with h | h | h | h <;> subst q
  · exact Nat.le_trans (pl 0 1) (pl _ _)
  · exact Nat.le_trans (pr 0 1) (pl _ _)
  · exact Nat.le_trans (pl 2 3) (pr _ _)
  · exact Nat.le_trans (pr 2 3) (pr _ _)

theorem k4_common_bag (T : Decomposition G) (K : K4Minor G) :
    ∃ i, i < T.m ∧ ∀ j, ∃ v, v ∈ K.branch j ∧ v ∈ T.bag i := by
  rcases connected_subtree T (K.connected 0) with ⟨a, ha⟩
  rcases connected_subtree T (K.connected 1) with ⟨b, hb⟩
  rcases connected_subtree T (K.connected 2) with ⟨c, hc⟩
  rcases connected_subtree T (K.connected 3) with ⟨d, hd⟩
  let tops : Fin 4 → Nat := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have htop : ∀ i, Subtree T (occurs T (K.branch i)) (tops i) := by
    intro i
    rcases four_cases i with h | h | h | h <;> subst i
    · simpa [tops] using ha
    · simpa [tops] using hb
    · simpa [tops] using hc
    · simpa [tops] using hd
  rcases max_top tops with ⟨p,hp⟩
  refine ⟨tops p, (htop p).mem.1, ?_⟩
  intro q
  by_cases e : q = p
  · subst q
    exact (htop p).mem.2
  · rcases K.touching q p e with ⟨u,v,hu,hv,he⟩
    rcases T.edge u v he with ⟨i,hi,hiu,hiv⟩
    have qi : occurs T (K.branch q) i := ⟨hi,u,hu,hiu⟩
    have pi : occurs T (K.branch p) i := ⟨hi,v,hv,hiv⟩
    exact ((htop q).rise qi ((htop p).chain pi) (hp q)).2

private theorem nodup_subset_length {l k : List (Fin n)} (hl : l.Nodup)
    (hs : ∀ a ∈ l, a ∈ k) : l.length ≤ k.length := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hne, hnodup⟩
    have ak := hs a (by simp)
    have hErase : (k.erase a).length = k.length - 1 := List.length_erase_of_mem ak
    have hSub : ∀ b ∈ t, b ∈ k.erase a := by
      intro b hb
      have hba : b ≠ a := by
        intro he
        subst b
        exact hne hb
      exact (List.mem_erase_of_ne hba).mpr (hs b (List.mem_cons_of_mem _ hb))
    have hLt := ih hnodup hSub
    have hPos : 0 < k.length := by
      cases k with
      | nil => cases ak
      | cons => simp
    simp only [List.length_cons]
    omega

theorem k4_not_width_two (K : K4Minor G) : ¬ WidthLE G 2 := by
  rintro ⟨T,h⟩
  rcases k4_common_bag T K with ⟨i,hi,hb⟩
  rcases hb 0 with ⟨a,ha,hma⟩
  rcases hb 1 with ⟨b,hhb,hmb⟩
  rcases hb 2 with ⟨c,hc,hmc⟩
  rcases hb 3 with ⟨d,hd,hmd⟩
  have opposite {p q x y} (hn : p ≠ q) (hx : x ∈ K.branch p)
      (hy : y ∈ K.branch q) : x ≠ y := by
    intro e
    subst y
    exact K.disjoint p q hn _ hx hy
  have nab := opposite (by decide : (0 : Fin 4) ≠ 1) ha hhb
  have nac := opposite (by decide : (0 : Fin 4) ≠ 2) ha hc
  have nad := opposite (by decide : (0 : Fin 4) ≠ 3) ha hd
  have nbc := opposite (by decide : (1 : Fin 4) ≠ 2) hhb hc
  have nbd := opposite (by decide : (1 : Fin 4) ≠ 3) hhb hd
  have ncd := opposite (by decide : (2 : Fin 4) ≠ 3) hc hd
  have nd : [a,b,c,d].Nodup := by simp [List.nodup_cons, nab, nac, nad, nbc, nbd, ncd]
  have sub : ∀ v ∈ [a,b,c,d], v ∈ T.bag i := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with e | e | e | e <;> subst v <;> assumption
  have lower := nodup_subset_length nd sub
  have upper := h i hi
  change 4 ≤ _ at lower
  omega


/-- Sparse finite checks: inspect only listed bag vertices and edge witnesses. -/
theorem widthFromEdgeRows {n m w : Nat}
    (bag : Nat → List (Fin n)) (parent : Nat → Nat) (top : Fin n → Nat)
    (rows : List (Fin n × Fin n × Fin m))
    (hparent : ∀ i : Fin m, 0 < i.val → parent i.val < i.val)
    (htop : ∀ v, top v < m ∧ v ∈ bag (top v))
    (hvisits : ((List.finRange m).all fun i =>
      (bag i.val).all fun v =>
        decide (top v ≤ i.val ∧ (i.val ≠ top v → v ∈ bag (parent i.val)))) = true)
    (hedges : (rows.all fun (u,v,i) => decide (u ∈ bag i.val ∧ v ∈ bag i.val)) = true)
    (hwidth : ∀ i : Fin m, (bag i.val).length ≤ w + 1) :
    WidthLE (graphOf n (rows.map fun (u,v,_) => (u.val,v.val))) w := by
  have visit (i : Fin m) (v : Fin n) (hv : v ∈ bag i.val) :
      top v ≤ i.val ∧ (i.val ≠ top v → v ∈ bag (parent i.val)) := by
    have hb := List.all_eq_true.mp hvisits i (List.mem_finRange i)
    exact of_decide_eq_true (List.all_eq_true.mp hb v hv)
  refine ⟨⟨m,bag,parent,top,?_,htop,?_,?_,?_⟩,?_⟩
  · intro i hp hm
    exact hparent ⟨i,hm⟩ hp
  · intro i v hm hv
    exact (visit ⟨i,hm⟩ v hv).1
  · intro i v hm hv hne
    exact (visit ⟨i,hm⟩ v hv).2 hne
  · intro u v he
    unfold graphOf at he
    rcases List.any_eq_true.mp he with ⟨ab,hab,hdir⟩
    rcases List.mem_map.mp hab with ⟨⟨a,b,i⟩,hrow,rfl⟩
    have hit : a ∈ bag i.val ∧ b ∈ bag i.val :=
      of_decide_eq_true (List.all_eq_true.mp hedges (a,b,i) hrow)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdir
    rcases hdir with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have hu : a = u := Fin.ext ha
      have hv : b = v := Fin.ext hb
      subst a
      subst b
      exact ⟨i.val,i.isLt,hit.1,hit.2⟩
    · have hu : b = u := Fin.ext hb
      have hv : a = v := Fin.ext ha
      subst a
      subst b
      exact ⟨i.val,i.isLt,hit.2,hit.1⟩
  · intro i hm
    exact hwidth ⟨i,hm⟩

end PlanarV2


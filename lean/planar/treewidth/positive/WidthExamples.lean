import PlanarWidth

/-!
Finite treewidth certificates for the supply graphs J, G3 and F3 of the paper.
The Lean vertex indices below are the existing witness indices.
-/
namespace PlanarV2

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Turn decidable finite bag conditions into a standard rooted decomposition. -/
theorem widthFromFin {n m w : Nat} {G : Graph n}
    (bag : Nat → List (Fin n)) (parent : Nat → Nat) (top : Fin n → Nat)
    (hparent : ∀ i : Fin m, 0 < i.val → parent i.val < i.val)
    (htop : ∀ v, top v < m ∧ v ∈ bag (top v))
    (hle : ∀ (i : Fin m) (v : Fin n), v ∈ bag i.val → top v ≤ i.val)
    (hup : ∀ (i : Fin m) (v : Fin n), v ∈ bag i.val → i.val ≠ top v → v ∈ bag (parent i.val))
    (hedge : ∀ u v, G u v = true → ∃ i : Fin m, u ∈ bag i.val ∧ v ∈ bag i.val)
    (hwidth : ∀ i : Fin m, (bag i.val).length ≤ w + 1) : WidthLE G w := by
  refine ⟨⟨m,bag,parent,top,?_,htop,?_,?_,?_⟩,?_⟩
  · intro i hp hm
    exact hparent ⟨i,hm⟩ hp
  · intro i v hm hv
    exact hle ⟨i,hm⟩ v hv
  · intro i v hm hv hne
    exact hup ⟨i,hm⟩ v hv hne
  · intro u v h
    rcases hedge u v h with ⟨i,hu,hv⟩
    exact ⟨i.val,i.isLt,hu,hv⟩
  · intro i hm
    exact hwidth ⟨i,hm⟩

private theorem four_cases_finite : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- The J physical edge list, in the pinned certificate's order. -/
def JEdges : List (Nat × Nat) := [
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
  (1, 15), (1, 10), (1, 17), (1, 11), (1, 19), (1, 12), (1, 23), (1, 14), (2, 15),
  (2, 16), (2, 10), (3, 16), (3, 10), (3, 18), (3, 11), (4, 17), (4, 18), (4, 11),
  (5, 19), (5, 20), (5, 12), (6, 20), (6, 12), (6, 21), (6, 13), (7, 21), (7, 22),
  (7, 13), (8, 22), (8, 13), (8, 24), (8, 14), (9, 23), (9, 24), (9, 14)]

def J : Graph 25 := graphOf 25 JEdges

private def JBag (i : Nat) : List (Fin 25) :=
  ([[0, 1, 2, 3], [0, 1, 3, 4], [0, 1, 4, 5], [0, 1, 5, 6], [0, 1, 6, 8], [0, 6, 7, 8], [0, 1, 8, 9], [10, 1, 2, 3], [11, 1, 3, 4], [12, 1, 5, 6], [13, 6, 7, 8], [14, 1, 8, 9], [15, 1, 2], [16, 2, 3], [17, 1, 4], [18, 3, 4], [19, 1, 5], [20, 5, 6], [21, 6, 7], [22, 7, 8], [23, 1, 9], [24, 8, 9]] :
    List (List (Fin 25))).getD i []

private def JParent (i : Nat) : Nat := ([0, 0, 1, 2, 3, 4, 4, 0, 1, 3, 5, 6, 0, 0, 1, 1, 2, 3, 5, 5, 6, 6] : List Nat).getD i 0
private def JTop (v : Fin 25) : Nat := ([0, 0, 0, 0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).getD v.val 0

theorem J_width_le_three : WidthLE J 3 := by
  refine widthFromFin (m := 22) JBag JParent JTop ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private def JBranches (i : Fin 4) : List (Fin 25) :=
  match i.val with
  | 0 => [0]
  | 1 => [1, 15]
  | 2 => [2, 16]
  | _ => [3, 11]

private theorem JConnected : ∀ i : Fin 4, ConnectedBranch J (JBranches i) := by
  intro i
  rcases four_cases_finite i with h | h | h | h <;> subst i
  · exact .single 0
  · exact .join (u := 1) (v := 15) (.single 1) (.single 15) (by decide) (by decide) (by decide)
  · exact .join (u := 2) (v := 16) (.single 2) (.single 16) (by decide) (by decide) (by decide)
  · exact .join (u := 3) (v := 11) (.single 3) (.single 11) (by decide) (by decide) (by decide)

def JMinor : K4Minor J :=
  ⟨JBranches, JConnected, by decide, by decide⟩

theorem J_not_width_two : ¬ WidthLE J 2 := k4_not_width_two JMinor

theorem J_width_exactly_three : WidthExactlyThree J :=
  ⟨J_width_le_three, J_not_width_two⟩

/-- The G3 physical edge list, in the pinned certificate's order. -/
def G3Edges : List (Nat × Nat) := [
  (0, 1), (7, 1), (8, 1), (9, 1), (7, 2), (7, 4), (8, 4), (8, 6), (9, 2),
  (17, 6), (3, 2), (3, 4), (5, 4), (5, 6), (0, 2), (0, 4), (0, 6), (15, 1),
  (16, 1), (17, 1), (15, 10), (15, 12), (16, 12), (16, 14), (17, 10), (25, 14), (11, 10),
  (11, 12), (13, 12), (13, 14), (0, 10), (0, 12), (0, 14), (23, 1), (24, 1), (25, 1),
  (26, 1), (23, 18), (23, 20), (24, 20), (24, 22), (25, 18), (26, 22), (19, 18), (19, 20),
  (21, 20), (21, 22), (0, 18), (0, 20), (0, 22)]

def G3 : Graph 27 := graphOf 27 G3Edges

private def G3Bag (i : Nat) : List (Fin 27) :=
  ([[0, 1, 2, 4], [0, 1, 4, 6], [0, 1, 6, 10], [0, 1, 10, 12], [0, 1, 12, 14], [0, 1, 14, 18], [0, 1, 18, 20], [0, 1, 20, 22], [3, 2, 4], [5, 4, 6], [7, 1, 2, 4], [8, 1, 4, 6], [9, 1, 2], [11, 10, 12], [13, 12, 14], [15, 1, 10, 12], [16, 1, 12, 14], [17, 6, 1, 10], [19, 18, 20], [21, 20, 22], [23, 1, 18, 20], [24, 1, 20, 22], [25, 14, 1, 18], [26, 1, 22]] :
    List (List (Fin 27))).getD i []

private def G3Parent (i : Nat) : Nat := ([0, 0, 1, 2, 3, 4, 5, 6, 0, 1, 0, 1, 0, 3, 4, 3, 4, 2, 6, 7, 6, 7, 5, 7] : List Nat).getD i 0
private def G3Top (v : Fin 27) : Nat := ([0, 0, 0, 8, 0, 9, 1, 10, 11, 12, 2, 13, 3, 14, 4, 15, 16, 17, 5, 18, 6, 19, 7, 20, 21, 22, 23] : List Nat).getD v.val 0

theorem G3_width_le_three : WidthLE G3 3 := by
  refine widthFromFin (m := 24) G3Bag G3Parent G3Top ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private def G3Branches (i : Fin 4) : List (Fin 27) :=
  match i.val with
  | 0 => [0]
  | 1 => [1, 9, 8]
  | 2 => [2, 3]
  | _ => [4]

private theorem G3Connected : ∀ i : Fin 4, ConnectedBranch G3 (G3Branches i) := by
  intro i
  rcases four_cases_finite i with h | h | h | h <;> subst i
  · exact .single 0
  · exact .join (u := 1) (v := 8) (.join (u := 1) (v := 9) (.single 1) (.single 9) (by decide) (by decide) (by decide)) (.single 8) (by decide) (by decide) (by decide)
  · exact .join (u := 2) (v := 3) (.single 2) (.single 3) (by decide) (by decide) (by decide)
  · exact .single 4

def G3Minor : K4Minor G3 :=
  ⟨G3Branches, G3Connected, by decide, by decide⟩

theorem G3_not_width_two : ¬ WidthLE G3 2 := k4_not_width_two G3Minor

theorem G3_width_exactly_three : WidthExactlyThree G3 :=
  ⟨G3_width_le_three, G3_not_width_two⟩

/-- The F3 physical edge list, in the pinned certificate's order. -/
def F3Edges : List (Nat × Nat) := [
  (0, 1), (8, 1), (9, 1), (7, 1), (10, 1), (8, 2), (8, 4), (9, 4), (9, 6),
  (7, 2), (10, 6), (3, 2), (3, 4), (5, 4), (5, 6), (0, 2), (0, 4), (0, 6),
  (17, 1), (18, 1), (16, 1), (19, 1), (17, 11), (17, 13), (18, 13), (18, 15), (16, 11),
  (19, 15), (12, 11), (12, 13), (14, 13), (14, 15), (0, 11), (0, 13), (0, 15), (26, 1),
  (27, 1), (25, 1), (28, 1), (26, 20), (26, 22), (27, 22), (27, 24), (25, 20), (28, 24),
  (21, 20), (21, 22), (23, 22), (23, 24), (0, 20), (0, 22), (0, 24)]

def F3 : Graph 29 := graphOf 29 F3Edges

private def F3Bag (i : Nat) : List (Fin 29) :=
  ([[0, 1, 2, 4], [0, 1, 4, 6], [0, 1, 6, 11], [0, 1, 11, 13], [0, 1, 13, 15], [0, 1, 15, 20], [0, 1, 20, 22], [0, 1, 22, 24], [3, 2, 4], [5, 4, 6], [7, 1, 2], [8, 1, 2, 4], [9, 1, 4, 6], [10, 1, 6], [12, 11, 13], [14, 13, 15], [16, 1, 11], [17, 1, 11, 13], [18, 1, 13, 15], [19, 1, 15], [21, 20, 22], [23, 22, 24], [25, 1, 20], [26, 1, 20, 22], [27, 1, 22, 24], [28, 1, 24]] :
    List (List (Fin 29))).getD i []

private def F3Parent (i : Nat) : Nat := ([0, 0, 1, 2, 3, 4, 5, 6, 0, 1, 0, 0, 1, 1, 3, 4, 2, 3, 4, 4, 6, 7, 5, 6, 7, 7] : List Nat).getD i 0
private def F3Top (v : Fin 29) : Nat := ([0, 0, 0, 8, 0, 9, 1, 10, 11, 12, 13, 2, 14, 3, 15, 4, 16, 17, 18, 19, 5, 20, 6, 21, 7, 22, 23, 24, 25] : List Nat).getD v.val 0

theorem F3_width_le_three : WidthLE F3 3 := by
  refine widthFromFin (m := 26) F3Bag F3Parent F3Top ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

private def F3Branches (i : Fin 4) : List (Fin 29) :=
  match i.val with
  | 0 => [0]
  | 1 => [1, 7, 9]
  | 2 => [2, 3]
  | _ => [4]

private theorem F3Connected : ∀ i : Fin 4, ConnectedBranch F3 (F3Branches i) := by
  intro i
  rcases four_cases_finite i with h | h | h | h <;> subst i
  · exact .single 0
  · exact .join (u := 1) (v := 9) (.join (u := 1) (v := 7) (.single 1) (.single 7) (by decide) (by decide) (by decide)) (.single 9) (by decide) (by decide) (by decide)
  · exact .join (u := 2) (v := 3) (.single 2) (.single 3) (by decide) (by decide) (by decide)
  · exact .single 4

def F3Minor : K4Minor F3 :=
  ⟨F3Branches, F3Connected, by decide, by decide⟩

theorem F3_not_width_two : ¬ WidthLE F3 2 := k4_not_width_two F3Minor

theorem F3_width_exactly_three : WidthExactlyThree F3 :=
  ⟨F3_width_le_three, F3_not_width_two⟩

end PlanarV2

#print axioms PlanarV2.k4_not_width_two
#print axioms PlanarV2.J_width_exactly_three
#print axioms PlanarV2.G3_width_exactly_three
#print axioms PlanarV2.F3_width_exactly_three


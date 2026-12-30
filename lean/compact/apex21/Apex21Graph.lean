import Std

namespace Apex21

abbrev V := Fin 21
abbrev E := Fin 38
abbrev K := Fin 9
abbrev Slot := Fin 47

/-- The topological order is
    K', J', X', I', U, L', B, T, E', D', Z, D, E, T', B', U', L, I, X, J, K. -/
def apex : V := 10

/-- Each undirected edge occurs once, oriented in the direction of the code. -/
def edge (e : E) : V × V :=
  (#[(0, 1), (0, 3), (1, 2), (1, 5), (2, 3), (2, 8), (2, 10),
    (3, 4), (3, 5), (4, 6), (4, 7), (4, 11), (5, 9), (5, 16),
    (6, 10), (6, 12), (7, 8), (7, 13), (8, 9), (8, 14), (9, 10),
    (9, 15), (10, 11), (10, 14), (10, 18), (11, 12), (11, 16), (12, 13),
    (12, 18), (13, 15), (14, 15), (15, 17), (16, 17), (16, 19), (17, 18),
    (17, 20), (18, 19), (19, 20)])[e.val]'e.isLt

def dem (k : K) : V × V :=
  (#[(4, 15), (4, 18), (2, 15), (2, 20), (0, 18),
    (0, 14), (6, 20), (7, 19), (1, 13)])[k.val]'k.isLt

def height (v : V) : Nat :=
  (#[0, 1, 2, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 9, 12, 10, 13, 14, 15, 16])[v.val]'v.isLt

theorem edgeOrder : ∀ e : E, (edge e).1 < (edge e).2 := by decide
theorem edgeUnique : ((List.finRange 38).map edge).Nodup := by decide
theorem demOrder : ∀ k : K, (dem k).1 < (dem k).2 := by decide
theorem demUnique : ((List.finRange 9).map dem).Nodup := by decide
theorem apexNonterminal : ∀ k : K, (dem k).1 ≠ apex ∧ (dem k).2 ≠ apex := by decide
theorem heightStrict : ∀ e : E, height (edge e).1 < height (edge e).2 := by decide
theorem heightBound : ∀ v : V, height v ≤ 16 := by decide

/-- An input port carries an independent source value. Its gate is a decoder. -/
inductive Port where
  | input (k : K)
  | wire (e : E)
deriving DecidableEq, Inhabited

def arrow : Port → V × V
  | .input k => (dem k).swap
  | .wire e => edge e

/-- The closed circuit has a directed arc for every gate, including feedback. -/
def closed (s : Slot) : V × V :=
  (#[(6, 10), (9, 10), (2, 10), (4, 11), (9, 15), (6, 12), (8, 14),
    (7, 13), (5, 16), (4, 6), (14, 15), (4, 7), (13, 15), (10, 14),
    (10, 11), (10, 18), (11, 16), (5, 9), (11, 12), (8, 9), (12, 13),
    (12, 18), (2, 8), (16, 17), (3, 5), (16, 19), (1, 5), (17, 18),
    (2, 3), (17, 20), (0, 3), (18, 0), (18, 19), (1, 2), (19, 7),
    (13, 1), (19, 20), (0, 1), (20, 2), (7, 8), (3, 4), (15, 4),
    (18, 4), (20, 6), (15, 17), (14, 0), (15, 2)])[s.val]'s.isLt

/-- Cut the arcs directed backwards in the vertex order. -/
def cut (s : Slot) : Port :=
  (#[.wire 14, .wire 20, .wire 6, .wire 11, .wire 21, .wire 15,
    .wire 19, .wire 17, .wire 13, .wire 9, .wire 30, .wire 10,
    .wire 29, .wire 23, .wire 22, .wire 24, .wire 26, .wire 12,
    .wire 25, .wire 18, .wire 27, .wire 28, .wire 5, .wire 32,
    .wire 8, .wire 33, .wire 3, .wire 34, .wire 4, .wire 35,
    .wire 1, .input 4, .wire 36, .wire 2, .input 7, .input 8,
    .wire 37, .wire 0, .input 3, .wire 16, .wire 7, .input 0,
    .input 1, .input 6, .wire 31, .input 5, .input 2])[s.val]'s.isLt

def slot : Port → Slot
  | .input k => (#[41, 42, 46, 38, 31, 45, 43, 34, 35])[k.val]'k.isLt
  | .wire e =>
    (#[37, 30, 33, 26, 28, 22, 2, 40, 24, 9, 11, 3, 17, 8, 0, 5,
      39, 7, 19, 6, 1, 4, 14, 13, 15, 18, 16, 20, 21, 12, 10, 44,
      23, 25, 27, 29, 32, 36])[e.val]'e.isLt

theorem slotCut : ∀ s : Slot, slot (cut s) = s := by decide

theorem cutSlot : ∀ p : Port, cut (slot p) = p := by
  have hi : ∀ k : K, cut (slot (.input k)) = .input k := by decide
  have hw : ∀ e : E, cut (slot (.wire e)) = .wire e := by decide
  rintro (k | e)
  · exact hi k
  · exact hw e

theorem arcCut : ∀ s : Slot, arrow (cut s) = closed s := by decide

theorem arcSlot (p : Port) : closed (slot p) = arrow p := by
  rw [← arcCut, cutSlot]

theorem cutCriterion (s : Slot) :
    (closed s).2 < (closed s).1 ↔ ∃ k, cut s = .input k := by
  rw [← arcCut]
  cases cut s with
  | input k => exact iff_of_true (demOrder k) ⟨k, rfl⟩
  | wire e =>
    apply iff_of_false
    · exact Nat.not_lt.mpr (Nat.le_of_lt (edgeOrder e))
    · rintro ⟨_, h⟩
      contradiction

/-- In the other opening of this same circuit, slots 0 through 8 are feedback. -/
def firstRank (v : V) : V :=
  (#[10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 3, 5, 2, 6, 4, 7, 8, 9, 11])[v.val]'v.isLt

def firstInput (k : K) : Slot := ⟨k.val, by omega⟩

theorem firstOrder : ((List.finRange 21).map firstRank).Nodup := by decide

theorem firstBackward : ∀ k : K,
    firstRank (closed (firstInput k)).2 < firstRank (closed (firstInput k)).1 := by decide

theorem firstForward : ∀ s : Slot, 9 ≤ s.val →
    firstRank (closed s).1 < firstRank (closed s).2 := by decide

theorem disjointCuts : ∀ k : K, 9 ≤ (slot (.input k)).val := by decide

end Apex21

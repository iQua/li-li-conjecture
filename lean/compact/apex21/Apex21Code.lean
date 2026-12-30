import Apex21Graph

namespace Apex21

abbrev Word := Bool × Bool
abbrev Payload := K → Word

/-- The nonzero scalars of F₂[z]/(z² + z + 1), in basis (1, z). -/
inductive Scalar where
  | one | z | z1

def add (a b : Word) : Word := (a.1 ^^ b.1, a.2 ^^ b.2)

def scale : Scalar → Word → Word
  | .one, a => a
  | .z, a => (a.2, a.1 ^^ a.2)
  | .z1, a => (a.1 ^^ a.2, a.1)

/-- Each pair names a scalar and the incident closed arc carrying its argument. -/
def terms (s : Slot) : List (Scalar × Slot) :=
  (#[[(.one, 9), (.one, 43)], [(.z, 17), (.z1, 19)],
    [(.one, 46), (.one, 38), (.z1, 33)], [(.one, 40), (.one, 41), (.z, 42)],
    [(.z, 17), (.z, 19)], [(.one, 9), (.z, 43)],
    [(.z, 39), (.z1, 22)], [(.z, 34), (.one, 11)],
    [(.one, 24), (.one, 26)], [(.one, 40), (.one, 41), (.one, 42)],
    [(.z, 13), (.z1, 6)], [(.one, 40), (.z, 41)],
    [(.z1, 20), (.one, 7)], [(.z1, 1), (.z, 2)],
    [(.one, 0), (.one, 1), (.one, 2)], [(.one, 0), (.z1, 1), (.z1, 2)],
    [(.z1, 3), (.one, 14)], [(.z, 24), (.z1, 26)],
    [(.one, 3), (.one, 14)], [(.one, 39), (.one, 22)],
    [(.z, 18), (.one, 5)], [(.z1, 18), (.one, 5)],
    [(.z, 46), (.one, 38), (.z1, 33)], [(.one, 16), (.z1, 8)],
    [(.z1, 28), (.z, 30)], [(.one, 16), (.one, 8)],
    [(.one, 35), (.z1, 37)], [(.one, 23), (.z1, 44)],
    [(.z1, 38), (.z1, 33)], [(.one, 23), (.z, 44)],
    [(.one, 45), (.z1, 31)], [(.z1, 15), (.one, 21), (.z, 27)],
    [(.z1, 15), (.one, 21), (.one, 27)], [(.z1, 35), (.one, 37)],
    [(.one, 32), (.z1, 25)], [(.one, 20), (.one, 7)],
    [(.z1, 32), (.one, 25)], [(.z, 45), (.z1, 31)],
    [(.z, 36), (.one, 29)], [(.z, 34), (.z, 11)],
    [(.one, 28), (.one, 30)], [(.one, 10), (.z, 4), (.z1, 12)],
    [(.z1, 15), (.z1, 21)], [(.z1, 36), (.z1, 29)],
    [(.z1, 10), (.one, 4), (.z1, 12)], [(.z1, 13), (.z1, 6)],
    [(.z1, 10), (.z1, 4)]])[s.val]'s.isLt

theorem incident : ∀ s : Slot, ∀ t ∈ terms s, (closed t.2).2 = (closed s).1 := by
  decide

/-- A gate reads the new input at every cut arc and the transmitted value elsewhere. -/
def run (env : Port → Word) : List (Scalar × Slot) → Word
  | [] => (false, false)
  | (a, s) :: ts => add (scale a (env (cut s))) (run env ts)

theorem runLocal (p : Port) (x y : Port → Word)
    (h : ∀ q, (arrow q).2 = (arrow p).1 → x q = y q) :
    run x (terms (slot p)) = run y (terms (slot p)) := by
  have hs : ∀ t ∈ terms (slot p), (arrow (cut t.2)).2 = (arrow p).1 := by
    intro t ht
    rw [arcCut, incident (slot p) t ht, arcSlot]
  generalize terms (slot p) = ts at *
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.forall_mem_cons] at hs
    simp only [run, h _ hs.1, ih hs.2]

namespace Linear

abbrev Var := K × Bool
abbrev Row := List Var
abbrev Matrix := Row × Row

def key (v : Var) := 2 * v.1.val + v.2.toNat

def read (x : Payload) (v : Var) := if v.2 then (x v.1).2 else (x v.1).1

def parity (x : Payload) : Row → Bool
  | [] => false
  | v :: us => read x v ^^ parity x us

def eval (x : Payload) (a : Matrix) : Word := (parity x a.1, parity x a.2)

/-- Insert one coordinate into a sorted parity expression, cancelling a duplicate. -/
def toggle (v : Var) : Row → Row
  | [] => [v]
  | u :: us =>
    if v = u then us else if key v < key u then v :: u :: us else u :: toggle v us

def merge : Row → Row → Row
  | [], vs => vs
  | u :: us, vs => toggle u (merge us vs)

theorem parityToggle (x : Payload) (v : Var) (us : Row) :
    parity x (toggle v us) = (read x v ^^ parity x us) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [toggle, parity]
    split
    · subst u
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · split
      · rfl
      · rw [parity, ih, Bool.xor_left_comm]

theorem parityMerge (x : Payload) (us vs : Row) :
    parity x (merge us vs) = (parity x us ^^ parity x vs) := by
  induction us with
  | nil => simp [merge, parity]
  | cons u us ih => rw [merge, parityToggle, ih, parity, Bool.xor_assoc]

def plus (a b : Matrix) : Matrix := (merge a.1 b.1, merge a.2 b.2)

def times : Scalar → Matrix → Matrix
  | .one, a => a
  | .z, a => (a.2, merge a.1 a.2)
  | .z1, a => (merge a.1 a.2, a.1)

theorem evalPlus (x : Payload) (a b : Matrix) :
    eval x (plus a b) = add (eval x a) (eval x b) := by
  simp [eval, plus, add, parityMerge]

theorem evalTimes (x : Payload) (s : Scalar) (a : Matrix) :
    eval x (times s a) = scale s (eval x a) := by
  cases s <;> simp [eval, times, scale, parityMerge]

def basis (k : K) : Matrix := ([(k, false)], [(k, true)])

theorem evalBasis (x : Payload) (k : K) : eval x (basis k) = x k := by
  simp [eval, basis, parity, read]

/-- Two binary linear forms per edge. -/
def wireMatrix (e : E) : Matrix :=
  (#[([(4, false), (4, true), (5, true)],
      [(4, false), (5, false), (5, true)]),
    ([(4, false), (4, true), (5, false)],
      [(4, false), (5, true)]),
    ([(4, false), (4, true), (5, true), (8, false), (8, true)],
      [(4, false), (5, false), (5, true), (8, false)]),
    ([(4, true), (5, false), (8, false)],
      [(4, false), (4, true), (5, true), (8, true)]),
    ([(3, false), (3, true), (4, true), (5, false), (8, true)],
      [(3, false), (4, false), (4, true), (5, true), (8, false), (8, true)]),
    ([(2, true), (3, false), (4, true), (5, false), (8, true)],
      [(2, false), (2, true), (3, true), (4, false), (4, true), (5, true), (8, false), (8, true)]),
    ([(2, false), (3, false), (4, true), (5, false), (8, true)],
      [(2, true), (3, true), (4, false), (4, true), (5, true), (8, false), (8, true)]),
    ([(3, false), (3, true), (4, false), (8, true)],
      [(3, false), (4, true), (8, false), (8, true)]),
    ([(3, true), (5, false), (8, false)],
      [(3, false), (3, true), (5, true), (8, true)]),
    ([(0, false), (1, false), (3, false), (3, true), (4, false), (8, true)],
      [(0, true), (1, true), (3, false), (4, true), (8, false), (8, true)]),
    ([(0, true), (3, false), (3, true), (4, false), (8, true)],
      [(0, false), (0, true), (3, false), (4, true), (8, false), (8, true)]),
    ([(0, false), (1, true), (3, false), (3, true), (4, false), (8, true)],
      [(0, true), (1, false), (1, true), (3, false), (4, true), (8, false), (8, true)]),
    ([(3, false), (3, true), (4, false), (5, false), (8, false)],
      [(3, false), (4, true), (5, true), (8, true)]),
    ([(3, true), (4, true)],
      [(3, false), (3, true), (4, false), (4, true)]),
    ([(0, false), (1, false), (3, false), (3, true), (4, false), (6, false), (8, true)],
      [(0, true), (1, true), (3, false), (4, true), (6, true), (8, false), (8, true)]),
    ([(0, false), (1, false), (3, false), (3, true), (4, false), (6, true), (8, true)],
      [(0, true), (1, true), (3, false), (4, true), (6, false), (6, true), (8, false), (8, true)]),
    ([(0, false), (0, true), (3, false), (4, true), (7, true), (8, false), (8, true)],
      [(0, false), (3, true), (4, false), (4, true), (7, false), (7, true), (8, false)]),
    ([(0, true), (3, false), (3, true), (4, false), (7, true), (8, true)],
      [(0, false), (0, true), (3, false), (4, true), (7, false), (7, true), (8, false), (8, true)]),
    ([(0, false), (0, true), (2, true), (5, false), (7, true), (8, false)],
      [(0, false), (2, false), (2, true), (5, true), (7, false), (7, true), (8, true)]),
    ([(0, false), (2, false), (3, false), (4, true), (5, false), (5, true), (7, false), (7, true)],
      [(0, true), (2, true), (3, true), (4, false), (4, true), (5, false), (7, false)]),
    ([(0, true), (2, false), (3, false), (4, true), (5, false), (7, false), (8, false)],
      [(0, false), (0, true), (2, true), (3, true), (4, false), (4, true), (5, true), (7, true), (8, true)]),
    ([(0, false), (2, false), (2, true), (3, false), (4, true), (7, false), (7, true)],
      [(0, true), (2, false), (3, true), (4, false), (4, true), (7, false)]),
    ([(0, false), (0, true), (1, false), (3, false), (3, true), (4, false), (6, false), (7, false), (8, false)],
      [(0, false), (1, true), (3, false), (4, true), (6, true), (7, true), (8, true)]),
    ([(0, false), (2, false), (3, false), (4, true), (5, false), (7, false), (7, true)],
      [(0, true), (2, true), (3, true), (4, false), (4, true), (5, true), (7, false)]),
    ([(1, false), (3, false), (3, true), (4, false), (6, false), (7, false), (7, true)],
      [(1, true), (3, false), (4, true), (6, true), (7, false)]),
    ([(0, true), (1, false), (1, true), (6, false), (7, false), (8, false), (8, true)],
      [(0, false), (0, true), (1, false), (6, true), (7, true), (8, false)]),
    ([(3, false), (4, true), (6, false), (7, false)],
      [(3, true), (4, false), (4, true), (6, true), (7, true)]),
    ([(0, true), (3, false), (3, true), (4, false), (7, true), (8, false), (8, true)],
      [(0, false), (0, true), (3, false), (4, true), (7, false), (7, true), (8, false)]),
    ([(1, false), (1, true), (3, false), (3, true), (4, false), (6, false), (7, false), (7, true)],
      [(1, false), (3, false), (4, true), (6, true), (7, false)]),
    ([(0, false), (0, true), (3, false), (4, true), (7, false), (7, true)],
      [(0, false), (3, true), (4, false), (4, true), (7, false)]),
    ([(0, false), (2, false), (3, false), (4, true), (7, false), (7, true)],
      [(0, true), (2, true), (3, true), (4, false), (4, true), (7, false)]),
    ([(3, false), (4, true), (7, false), (7, true)],
      [(3, true), (4, false), (4, true), (7, false)]),
    ([(4, false), (4, true), (6, false), (7, false)],
      [(4, false), (6, true), (7, true)]),
    ([(3, false), (3, true), (6, false), (7, false)],
      [(3, false), (6, true), (7, true)]),
    ([(3, false), (3, true), (4, true), (6, false), (7, false), (7, true)],
      [(3, false), (4, false), (4, true), (6, true), (7, false)]),
    ([(3, true), (6, false)],
      [(3, false), (3, true), (6, true)]),
    ([(3, true), (6, false), (6, true), (7, true)],
      [(3, false), (3, true), (6, false), (7, false), (7, true)]),
    ([(3, true), (6, false), (6, true)],
      [(3, false), (3, true), (6, false)])])[e.val]'e.isLt

def rows : Port → Matrix
  | .input k => basis k
  | .wire e => wireMatrix e

def compose : List (Scalar × Slot) → Matrix
  | [] => ([], [])
  | (a, s) :: ts => plus (times a (rows (cut s))) (compose ts)

theorem evalCompose (x : Payload) (ts : List (Scalar × Slot)) :
    eval x (compose ts) = run (fun p => eval x (rows p)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [compose, evalPlus, evalTimes, ih, run]

theorem certified : ∀ s : Slot, compose (terms s) = rows (cut s) := by decide

end Linear

def observe (x : Payload) (p : Port) : Word := Linear.eval x (Linear.rows p)
def symbol (x : Payload) (e : E) : Word := observe x (.wire e)

theorem observeInput (x : Payload) (k : K) : observe x (.input k) = x k :=
  Linear.evalBasis x k

/-- All 47 identities hold on arbitrary independent two-bit inputs. -/
theorem gateCorrect (x : Payload) (p : Port) :
    run (observe x) (terms (slot p)) = observe x p := by
  unfold observe
  rw [← Linear.evalCompose, Linear.certified, cutSlot]

theorem decode (x : Payload) (k : K) :
    run (observe x) (terms (slot (.input k))) = x k := by
  rw [gateCorrect, observeInput]

def SameView (v : V) (x y : Payload) : Prop :=
  (∀ k, (dem k).1 = v → x k = y k) ∧
  (∀ e, (edge e).2 = v → symbol x e = symbol y e)

theorem localGate (p : Port) (x y : Payload) (h : SameView (arrow p).1 x y) :
    observe x p = observe y p := by
  rw [← gateCorrect x p, ← gateCorrect y p]
  apply runLocal
  rintro (k | e) hq
  · rw [observeInput, observeInput]
    exact h.1 k hq
  · exact h.2 e hq

theorem wireLocal (e : E) (x y : Payload) (h : SameView (edge e).1 x y) :
    symbol x e = symbol y e :=
  localGate (.wire e) x y h

theorem decodeLocal (k : K) (x y : Payload) (h : SameView (dem k).2 x y) :
    x k = y k := by
  rw [← observeInput x k, ← observeInput y k]
  exact localGate (.input k) x y h

def combine (x y : Payload) : Payload := fun k => add (x k) (y k)

theorem Linear.parityCombine (x y : Payload) (us : Linear.Row) :
    Linear.parity (combine x y) us = (Linear.parity x us ^^ Linear.parity y us) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have h : Linear.read (combine x y) u = (Linear.read x u ^^ Linear.read y u) := by
      rcases u with ⟨k, i⟩
      cases i <;> rfl
    rw [Linear.parity, Linear.parity, Linear.parity, h, ih,
        Bool.xor_assoc, Bool.xor_assoc, Bool.xor_left_comm (Linear.read y u)]

theorem symbolLinear (x y : Payload) (e : E) :
    symbol (combine x y) e = add (symbol x e) (symbol y e) := by
  simp only [symbol, observe, Linear.eval, Linear.parityCombine, add]

/-- Read the first opening's nine inputs on a solution of the second opening. -/
def firstPayload (x : Payload) : Payload := fun k => observe x (cut (firstInput k))

/-- The original topological order recovers the entire assignment from these inputs. -/
theorem firstInjective (x y : Payload) (h : firstPayload x = firstPayload y) : x = y := by
  have agree : ∀ m : Nat, ∀ p : Port, (firstRank (arrow p).2).val = m →
      observe x p = observe y p := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p hp
      by_cases hs : (slot p).val < 9
      · have hh := congrFun h ⟨(slot p).val, hs⟩
        change observe x (cut (slot p)) = observe y (cut (slot p)) at hh
        rw [cutSlot] at hh
        exact hh
      · have hr := firstForward (slot p) (Nat.le_of_not_lt hs)
        rw [arcSlot] at hr
        rw [← gateCorrect x, ← gateCorrect y]
        apply runLocal
        intro q hq
        apply ih (firstRank (arrow q).2).val _ q rfl
        rw [hq, ← hp]
        exact hr
  funext k
  rw [← observeInput x k, ← observeInput y k]
  exact agree _ _ rfl

end Apex21

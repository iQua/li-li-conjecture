import Network17

namespace Seventeen.Gates

abbrev Batch := Session → Bit → Bool
abbrev Position := Session × Bit

def positions : List Position :=
  (List.finRange 9).flatMap fun k => (List.finRange 3).map fun i => (k,i)

def offset (p : Position) : Nat := 3 * p.1.val + p.2.val

/-- A mask represents the XOR of the selected coordinates of a batch. -/
def partialValue (x : Batch) (m : Nat) (ps : List Position) : Bool :=
  ((ps.filter fun p => m.testBit (offset p)).map fun p => x p.1 p.2).foldr Bool.xor false

def value (x : Batch) (m : Nat) := partialValue x m positions

def basis (k : Session) (i : Bit) : Nat := 2 ^ offset (k,i)

private theorem basis_select : ∀ k i,
    (positions.filter fun p => (basis k i).testBit (offset p)) = [(k,i)] := by
  decide

theorem single (x : Batch) (k : Session) (i : Bit) : value x (basis k i) = x k i := by
  unfold value partialValue
  rw [basis_select]
  exact Bool.xor_false _

private theorem partial_cons (x : Batch) (m : Nat) (p : Position) (ps : List Position) :
    partialValue x m (p :: ps) =
      ((m.testBit (offset p) && x p.1 p.2) ^^ partialValue x m ps) := by
  unfold partialValue
  cases h : m.testBit (offset p) <;> simp [List.filter_cons, h]

private theorem bit_add : ∀ a b z x y : Bool,
    (((a ^^ b) && z) ^^ (x ^^ y)) = (((a && z) ^^ x) ^^ ((b && z) ^^ y)) := by
  decide

theorem additive (x : Batch) (m n : Nat) :
    value x (m ^^^ n) = (value x m ^^ value x n) := by
  unfold value
  induction positions with
  | nil => rfl
  | cons p ps ih =>
    rw [partial_cons, partial_cons, partial_cons, Nat.testBit_xor, ih, bit_add]

theorem zero (x : Batch) : value x 0 = false := by rfl

inductive Port where
  | src (k : Session)
  | wire (w : Lane)

abbrev Row := List (Fin 8 × Port)

/-- Each entry selects the input coordinates entering one output bit of
multiplication by c in the polynomial basis 1,z,z² with z³ = z+1. -/
def select (c : Fin 8) (i : Bit) : List Bit :=
  let table : Array (Vector (List Bit) 3) :=
    #[#v[[], [], []], #v[[0], [1], [2]],
      #v[[2], [0, 2], [1]], #v[[0, 2], [0, 1, 2], [1, 2]],
      #v[[1], [1, 2], [0, 2]], #v[[0, 1], [2], [0]],
      #v[[1, 2], [0, 1], [0, 1, 2]], #v[[0, 1, 2], [0], [0, 1]]]
  (table[c.val]'c.isLt).get i

def row (w : Lane) : Row :=
  (#[[(1, .src 0), (1, .src 3), (7, .src 4)],
    [(1, .src 0), (1, .src 4)],
    [(1, .src 0), (1, .src 3)],
    [(1, .src 2), (4, .src 5)],
    [(1, .src 2), (1, .src 5)],
    [(1, .wire 1), (1, .src 1)],
    [(3, .wire 1), (4, .src 1)],
    [(1, .wire 2), (1, .wire 4)],
    [(7, .wire 2), (4, .wire 4)],
    [(2, .wire 6), (3, .wire 8)],
    [(7, .wire 6), (7, .wire 8)],
    [(1, .wire 9), (4, .src 6), (1, .src 7)],
    [(1, .wire 9), (1, .src 7)],
    [(1, .wire 9), (1, .src 6)],
    [(1, .wire 11), (7, .wire 0), (6, .src 8)],
    [(1, .wire 11), (3, .wire 0), (3, .src 8)],
    [(1, .wire 11), (4, .wire 0), (1, .src 8)],
    [(1, .wire 12), (3, .wire 3)],
    [(1, .wire 12), (7, .wire 3)],
    [(1, .wire 14), (4, .wire 5)],
    [(1, .wire 14), (3, .wire 5)],
    [(3, .wire 15), (2, .wire 17), (2, .wire 7)],
    [(4, .wire 15), (5, .wire 17), (3, .wire 7)],
    [(6, .wire 15), (6, .wire 17), (1, .wire 7)],
    [(6, .wire 19), (4, .wire 21), (2, .wire 10)],
    [(4, .wire 19), (1, .wire 10)],
    [(4, .wire 24), (1, .wire 13)],
    [(7, .wire 24), (1, .wire 13)],
    [(5, .wire 16), (2, .wire 26)],
    [(2, .wire 16), (5, .wire 26)],
    [(1, .wire 18), (5, .wire 27)],
    [(6, .wire 22), (1, .wire 30)],
    [(4, .wire 20), (1, .wire 29)],
    [(7, .wire 19), (1, .wire 21)],
    [(6, .wire 22), (1, .wire 28)]] : Array Row)[w.val]'w.isLt

def decoder (k : Session) : Row :=
  (#[[(5, .wire 18), (1, .wire 27)],
    [(5, .wire 22), (7, .wire 28), (2, .wire 30)],
    [(7, .wire 20), (2, .wire 29)],
    [(6, .wire 23), (7, .wire 25), (7, .wire 33), (6, .wire 31), (5, .wire 34), (1, .wire 32)],
    [(2, .wire 25), (4, .wire 33), (7, .wire 31), (3, .wire 34), (1, .wire 32)],
    [(1, .wire 23), (5, .wire 25), (5, .wire 33), (3, .wire 31), (1, .wire 34), (2, .wire 32)],
    [(4, .wire 25), (6, .wire 33), (5, .wire 31), (4, .wire 34), (3, .wire 32)],
    [(1, .wire 23), (1, .wire 25), (3, .wire 33), (7, .wire 31), (4, .wire 34), (3, .wire 32)],
    [(4, .wire 23), (5, .wire 33), (5, .wire 34), (2, .wire 32)]] : Array Row)[k.val]'k.isLt

/-- The three global transfer rows of each lane, in session-major order. -/
def transfer (w : Lane) (i : Bit) : Nat :=
  let masks : Array (Vector Nat 3) :=
    #[#v[0x0007201, 0x0001402, 0x0003804],
    #v[0x0001001, 0x0002002, 0x0004004],
    #v[0x0000201, 0x0000402, 0x0000804],
    #v[0x0010040, 0x0030080, 0x0028100],
    #v[0x0008040, 0x0010080, 0x0020100],
    #v[0x0001009, 0x0002012, 0x0004024],
    #v[0x0005015, 0x0007037, 0x000602e],
    #v[0x0008241, 0x0010482, 0x0020904],
    #v[0x0010e87, 0x0030381, 0x0028743],
    #v[0x003e9ea, 0x000ba7e, 0x001f4f5],
    #v[0x000ca49, 0x0015e92, 0x0022d24],
    #v[0x02be9ea, 0x058ba7e, 0x095f4f5],
    #v[0x023e9ea, 0x040ba7e, 0x081f4f5],
    #v[0x007e9ea, 0x008ba7e, 0x011f4f5],
    #v[0x62bb7ed, 0x358c87f, 0x79592f6],
    #v[0x52ba3ef, 0x758e479, 0x695d8f3],
    #v[0x12bfde8, 0x2589678, 0x495bef0],
    #v[0x02068aa, 0x0403bbe, 0x0807575],
    #v[0x023682a, 0x041ba3e, 0x083f435],
    #v[0x62b97ff, 0x358a849, 0x795c2db],
    #v[0x62be7c0, 0x358b840, 0x795f2c0],
    #v[0x33c076d, 0x44409ff, 0x18c03b6],
    #v[0x73a3c28, 0x14ec638, 0x39d1e30],
    #v[0x10df000, 0x2121000, 0x404b000],
    #v[0x08b4e49, 0x0b9d292, 0x057a724],
    #v[0x3586200, 0x4cc3400, 0x1bc7800],
    #v[0x0be3b78, 0x0e6cfc8, 0x0cd1d98],
    #v[0x062d215, 0x083f437, 0x023682e],
    #v[0x3be7608, 0x4e69810, 0x1cd3220],
    #v[0x4cd4a40, 0x5735e80, 0x2e6ad00],
    #v[0x0c24e08, 0x062d210, 0x0e12620],
    #v[0x2119600, 0x6162800, 0x508c200],
    #v[0x795f200, 0x1be1400, 0x358b800],
    #v[0x1dafa00, 0x26f9e00, 0x4ff3c00],
    #v[0x16dae00, 0x2926200, 0x424d600]]
  (masks[w.val]'w.isLt).get i

def available (v : Site) : Port → Bool
  | .src k => (demand k).1 == v
  | .wire w => head w == v

def taps (r : Row) (i : Bit) : List (Port × Bit) :=
  r.flatMap fun term => (select term.1 i).map fun j => (term.2, j)

def mask : Port → Bit → Nat
  | .src k => basis k
  | .wire w => transfer w

def combine (read : Port → Bit → Bool) (r : Row) (i : Bit) : Bool :=
  ((taps r i).map fun p => read p.1 p.2).foldr Bool.xor false

def rowMask (r : Row) (i : Bit) : Nat :=
  ((taps r i).map fun p => mask p.1 p.2).foldr Nat.xor 0

def atSite (v : Site) (r : Row) (i : Bit) : Prop :=
  (taps r i).all (fun p => available v p.1) = true

theorem send_rows : ∀ w i,
    atSite (tail w) (row w) i ∧ rowMask (row w) i = transfer w i := by
  unfold atSite
  decide

theorem output_rows : ∀ k i,
    atSite (demand k).2 (decoder k) i ∧ rowMask (decoder k) i = basis k i := by
  unfold atSite
  decide

def readPort (x : Batch) : Port → Bit → Bool
  | .src k, i => x k i
  | .wire w, i => value x (transfer w i)

private theorem port_value (x : Batch) (a : Port) (i : Bit) :
    readPort x a i = value x (mask a i) := by
  cases a with
  | src k => exact (single x k i).symm
  | wire w => rfl

theorem combination (x : Batch) (r : Row) (i : Bit) :
    combine (readPort x) r i = value x (rowMask r i) := by
  unfold combine rowMask
  induction taps r i with
  | nil => exact (zero x).symm
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, port_value]
    exact (additive _ _ _).symm

theorem local_send (x : Batch) (w : Lane) (i : Bit) :
    combine (readPort x) (row w) i = value x (transfer w i) := by
  rw [combination, (send_rows w i).2]

theorem local_decode (x : Batch) (k : Session) (i : Bit) :
    combine (readPort x) (decoder k) i = x k i := by
  rw [combination, (output_rows k i).2, single]

theorem congruent {v : Site} {r : Row} {i : Bit} {f g : Port → Bit → Bool}
    (loc : atSite v r i) (h : ∀ a j, available v a = true → f a j = g a j) :
    combine f r i = combine g r i := by
  have agree (p : Port × Bit) (hp : p ∈ taps r i) : f p.1 p.2 = g p.1 p.2 :=
    h p.1 p.2 (List.all_eq_true.mp loc p hp)
  unfold combine
  rw [List.map_congr_left agree]

end Seventeen.Gates

#print axioms Seventeen.Gates.local_send
#print axioms Seventeen.Gates.local_decode

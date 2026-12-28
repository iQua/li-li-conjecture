import SubcubicModel

/-!
A local prescription and an independent certificate of its integer transfer.
The coefficient test proves an identity for arbitrary inputs, not a sample
of messages. Reduction modulo two gives an explicit XOR program.
-/

namespace Subcubic

def Row.coeff (r : Row) (i : Nat) : Int :=
  if r.pos.testBit i then 1 else if r.neg.testBit i then -1 else 0

def combine (read : Nat → Nat → Int) : List Tap → Int
  | [] => 0
  | t :: ts => (if t.neg then -read t.sender t.lane else read t.sender t.lane)
      + combine read ts

def xorInputs (read : Nat → Nat → Bool) : List Tap → Bool
  | [] => false
  | t :: ts => (read t.sender t.lane) ^^ xorInputs read ts

def dot (x a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => a n * x n + dot x a n

def unit (j i : Nat) : Int := if i = j then 1 else 0

namespace Net

def endpoints (g : Net) (k : Nat) := g.demand.getD k (0,0)

def coeff (g : Net) (v j i : Nat) := (g.row v j).coeff i

def signal (g : Net) (x : Nat → Int) (v j : Nat) := dot x (g.coeff v j) 22

def localOK (g : Net) (v j : Nat) : Bool :=
  let ts := (g.row v j).taps
  (ts.all fun t => g.incoming t.sender v && t.lane < g.width) &&
  ((List.range 22).all fun i =>
    g.coeff v j i == combine (fun u l => g.coeff u l i) ts)

def portOK (g : Net) (k j : Nat) : Bool :=
  let d := g.endpoints k
  let z := k*g.width+j
  z < 22 && (List.range 22).all fun i =>
    g.coeff d.1 j i == unit z i && g.coeff d.2 j i == unit z i

def localRows (g : Net) : Bool :=
  g.vertices.all fun v =>
    g.isSource v || (List.range g.width).all (g.localOK v)

def boundaryRows (g : Net) : Bool :=
  (List.range g.demand.length).all fun k => (List.range g.width).all (g.portOK k)

end Net

theorem dot_congr (x a b : Nat → Int) (n : Nat) (h : ∀ i < n, a i = b i) :
    dot x a n = dot x b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, h n (by omega), ih (fun i hi => h i (by omega))]

theorem dot_unit (x : Nat → Int) (j n : Nat) (hj : j < n) :
    dot x (unit j) n = x j := by
  have zero (m : Nat) (h : m ≤ j) : dot x (unit j) m = 0 := by
    induction m with
    | zero => rfl
    | succ k ih => simp [dot, unit, show k ≠ j by omega, ih (by omega)]
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      have : j = 0 := by omega
      subst j; simp [dot, unit]
    | succ k ih =>
      by_cases he : k+1 = j
      · subst j
        rw [dot, zero _ (Nat.le_refl _)]
        simp [unit]
      · rw [dot, ih (by omega)]
        simp [unit, he]

theorem dot_add (x a b : Nat → Int) (n : Nat) :
    dot x (fun i => a i + b i) n = dot x a n + dot x b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, ih, Int.add_mul]; omega

theorem dot_neg (x a : Nat → Int) (n : Nat) :
    dot x (fun i => -a i) n = -dot x a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, ih, Int.neg_mul]; omega

theorem dot_combine (x : Nat → Int) (a : Nat → Nat → Nat → Int) (ts : List Tap)
    (n : Nat) :
    dot x (fun i => combine (fun u j => a u j i) ts) n =
    combine (fun u j => dot x (a u j) n) ts := by
  induction ts with
  | nil =>
    simp only [combine]
    induction n with
    | zero => rfl
    | succ n ih => simp [dot, ih]
  | cons t ts ih =>
    cases ht : t.neg <;> simp only [combine, ht, Bool.false_eq_true, if_false,
      if_true, dot_add, dot_neg, ih]

def parity (z : Int) : Bool := decide (z % 2 = 1)

theorem parity_add (a b : Int) : parity (a+b) = (parity a ^^ parity b) := by
  cases ha : parity a <;> cases hb : parity b <;> simp [parity] at * <;> omega

theorem parity_neg (a : Int) : parity (-a) = parity a := by
  simp [parity]; omega

theorem parity_combine (f : Nat → Nat → Int) (ts : List Tap) :
    parity (combine f ts) = xorInputs (fun u j => parity (f u j)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ht : t.neg <;> simp [combine, xorInputs, ht, parity_add, parity_neg, ih]

namespace Net

def bit (g : Net) (x : Nat → Bool) (v j : Nat) : Bool :=
  parity (g.signal (fun i => if x i then 1 else 0) v j)

/-- The two local equalities, one over the integers and one over the bits.
The taps read only actual incoming neighbors and valid coordinates. -/
def LocalCode (g : Net) : Prop :=
  ∀ v, v < g.size → g.isSource v = false → ∀ j, j < g.width →
    (∀ t ∈ (g.row v j).taps, (t.sender,v) ∈ g.wires ∧ t.lane < g.width) ∧
    (∀ x, g.signal x v j = combine (g.signal x) (g.row v j).taps) ∧
    (∀ x, g.bit x v j = xorInputs (g.bit x) (g.row v j).taps)

theorem localCode {g : Net} (h : g.localRows = true) : g.LocalCode := by
  intro v hv hn j hj
  have h₁ := List.all_eq_true.mp h v (List.mem_range.mpr hv)
  simp only [hn, Bool.false_or] at h₁
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
  simp only [localOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h₂
  have localZ (x : Nat → Int) :
      g.signal x v j = combine (g.signal x) (g.row v j).taps := by
    unfold signal
    rw [← dot_combine]
    exact dot_congr _ _ _ _ h₂.2
  refine ⟨?_, localZ, ?_⟩
  · intro t ht
    exact ⟨(mem_wires ..).mpr (h₂.1 t ht).1, (h₂.1 t ht).2⟩
  · intro x
    unfold bit
    rw [localZ, parity_combine]

/-- Each session has its own input block. Its source has that block and its
sink recovers it, for all assignments of the 22 independent coordinates. -/
def Decodes (g : Net) : Prop :=
  ∀ k, k < g.demand.length → ∀ j, j < g.width →
    (∀ x, g.signal x (g.endpoints k).1 j = x (k*g.width+j) ∧
          g.signal x (g.endpoints k).2 j = x (k*g.width+j)) ∧
    (∀ x, g.bit x (g.endpoints k).1 j = x (k*g.width+j) ∧
          g.bit x (g.endpoints k).2 j = x (k*g.width+j))

theorem decodes {g : Net} (h : g.boundaryRows = true) : g.Decodes := by
  intro k hk j hj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr hj)
  simp only [portOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at h₂
  have identities (x : Nat → Int) :
      g.signal x (g.endpoints k).1 j = x (k*g.width+j) ∧
      g.signal x (g.endpoints k).2 j = x (k*g.width+j) :=
    ⟨(dot_congr _ _ _ _ (fun i hi => (h₂.2 i hi).1)).trans (dot_unit x _ _ h₂.1),
     (dot_congr _ _ _ _ (fun i hi => (h₂.2 i hi).2)).trans (dot_unit x _ _ h₂.1)⟩
  refine ⟨identities, fun x => ?_⟩
  unfold bit
  rw [(identities _).1, (identities _).2]
  cases x (k*g.width+j) <;> decide

end Net
end Subcubic

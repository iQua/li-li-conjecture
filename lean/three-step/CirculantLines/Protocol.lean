import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
A fixed-schedule, zero-error code on the natural opening. The three ports use
the order 1, m+1, m−1, where m = s+2. In the network results s ≥ 1. Each
physical slot has one direction and one bit in each round. An unused slot can
be padded by a constant bit. The direction can depend on the round and edge.

Local dependence is expressed extensionally. Equal local sources and equal
earlier incident transcripts must give the same sent bit. Thus a sending
function is well defined on every reachable view. Only physical slots are
observed, and a sink may use the entire transcript at its own site.
-/
namespace CirculantLines.Line

inductive Port
 | short | high | low
 deriving DecidableEq

instance : Fintype Port := ⟨{.short,.high,.low}, by intro x; cases x <;> simp⟩

def sites (s : ℕ) := 3*(s+2)
def delay (s : ℕ) : Port → ℕ
  | .short => 1
  | .high => s+3
  | .low => s+1

theorem bounds (s : ℕ) (d : Port) : 0 < delay s d ∧ delay s d < sites s := by
  cases d <;> simp [delay,sites] <;> omega

theorem distinct {s : ℕ} (hs : 1 ≤ s) : Function.Injective (delay s) := by
  intro d e h
  cases d <;> cases e <;> simp [delay] at * <;> omega

def sink (s : ℕ) (d : Port) (i : Fin (delay s d)) := sites s - delay s d + i.val

theorem sink_bounds (s : ℕ) (d : Port) (i : Fin (delay s d)) :
    0 < sink s d i ∧ sink s d i < sites s ∧ sink s d i + delay s d = sites s + i.val := by
  have h := bounds s d
  unfold sink
  omega

/-- A is the index set of the bits of one message. The message (d,i) starts
at i and must be recovered at sites s − delay s d + i. -/
abbrev Input (s : ℕ) (A : Type) := (d : Port) → Fin (delay s d) → A → Bool
abbrev Signals (s : ℕ) (A : Type) := Input s A → Port → ℕ → ℕ → Bool

variable {s T : ℕ} {A : Type}

def SameView (f : Signals s A) (x y : Input s A) (v t : ℕ) : Prop :=
  (∀ d i, i.val = v → x d i = y d i) ∧
  ∀ d j r, j + delay s d < sites s → (v = j ∨ v = j + delay s d) → r < t →
    f x d j r = f y d j r

structure Protocol (s : ℕ) (A : Type) (T : ℕ) where
  forward : Port → ℕ → ℕ → Bool
  signal : Signals s A
  send_local : ∀ x y d j t, j + delay s d < sites s → t < T →
    SameView signal x y (if forward d j t then j else j+delay s d) t →
    signal x d j t = signal y d j t
  recover : ∀ x y d i, SameView signal x y (sink s d i) T → x d i = y d i

/-- Vary only the three messages that originate at zero. -/
def atZero (s : ℕ) (a : Port → A → Bool) : Input s A :=
  fun d i => if i.val = 0 then a d else fun _ => false

def across (C : Protocol s A T) (a : Port → A → Bool) : Port → Fin T → Bool :=
  fun d t => C.signal (atZero s a) d 0 t.val

private theorem other_view {a b : Port → A → Bool} {v t : ℕ} {f : Signals s A}
    (hv : 0 < v) (h : ∀ r, r < t → ∀ d j, j + delay s d < sites s →
      f (atZero s a) d j r = f (atZero s b) d j r) :
    SameView f (atZero s a) (atZero s b) v t := by
  refine ⟨?_, fun d j r hj _ hr => h r hr d j hj⟩
  intro d i hi
  simp [atZero,hi,hv.ne']

/-- The outside of the singleton cut can be replayed, round by round. -/
theorem across_injective (C : Protocol s A T) : Function.Injective (across C) := by
  intro a b hab
  have replay : ∀ t, t < T → ∀ d j, j + delay s d < sites s →
      C.signal (atZero s a) d j t = C.signal (atZero s b) d j t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht d j hj
      by_cases he : j = 0
      · subst j
        exact congrFun (congrFun hab d) ⟨t,ht⟩
      apply C.send_local _ _ _ _ _ hj ht
      apply other_view
      · split <;> omega
      · exact fun r hr => ih r hr (hr.trans ht)
  funext d
  let i : Fin (delay s d) := ⟨0,(bounds s d).1⟩
  have v := other_view (sink_bounds s d i).1 replay
  have h := C.recover _ _ d i v
  simpa [atZero,i] using h

theorem cut (C : Protocol s A T) [Fintype A] : Fintype.card A ≤ T := by
  classical
  have h := Fintype.card_le_of_injective _ (across_injective C)
  have h3 : Fintype.card Port = 3 := by decide
  simp only [Fintype.card_fun,h3,Fintype.card_fin,Fintype.card_bool,← pow_mul] at h
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)
    (by decide)

def rates (s : ℕ) : Set ℝ := {r | ∃ (A : Type) (F : Fintype A) (T : ℕ),
  0 < T ∧ Nonempty (Protocol s A T) ∧ r = (@Fintype.card A F : ℝ)/T}

theorem rate_upper (s : ℕ) : (1:ℝ) ∈ upperBounds (rates s) := by
  rintro _ ⟨A,F,T,ht,⟨C⟩,rfl⟩
  have h : (0:ℝ) < T := by exact_mod_cast ht
  apply (div_le_iff₀ h).mpr
  rw [one_mul]
  exact_mod_cast cut C

end CirculantLines.Line

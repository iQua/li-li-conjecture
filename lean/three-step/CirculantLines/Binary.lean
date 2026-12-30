import CirculantLines.Queue
import Mathlib.Algebra.Ring.MinimalAxioms

namespace CirculantLines
namespace Binary

/-- The two coordinates of a + b α, with α² = 1+α. -/
structure Symbol where
  a : Bool
  b : Bool
  deriving DecidableEq

instance (p : Symbol → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p ⟨a,b⟩) ⟨fun h ⟨a,b⟩ => h a b,fun h a b => h ⟨a,b⟩⟩

instance : Zero Symbol := ⟨⟨false,false⟩⟩
instance : One Symbol := ⟨⟨true,false⟩⟩
instance : Add Symbol := ⟨fun x y => ⟨x.a ^^ y.a, x.b ^^ y.b⟩⟩
instance : Neg Symbol := ⟨id⟩
instance : Mul Symbol := ⟨fun x y => ⟨(x.a && y.a) ^^ (x.b && y.b),
  (x.a && y.b) ^^ (x.b && y.a) ^^ (x.b && y.b)⟩⟩

set_option maxHeartbeats 1500000 in
instance : CommRing Symbol := CommRing.ofMinimalAxioms
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def alpha : Symbol := ⟨false,true⟩
def beta : Symbol := ⟨true,true⟩
def gate : Gate Symbol := mix alpha beta

theorem binary_identity {s : ℕ} (q : State Symbol s) :
    run gate q (3*(s+2)) = q :=
  gate_identity alpha beta (by decide) (by decide) q

def bit (l : Bool) (x : Symbol) := if l then x.b else x.a

/-- Compute the three output coordinates from one bit of the short input
and both long symbols, without needing the other short bit. -/
def emit (l a : Bool) (y z : Symbol) : Bool × Bool × Bool :=
  (a ^^ bit l y ^^ bit l z, a ^^ bit l y ^^ bit l (alpha*z), a ^^ bit l (beta*y))

theorem causal (l : Bool) (x y z : Symbol) :
    emit l (bit l x) y z =
      (bit l (gate x y z).1, bit l (gate x y z).2.1, bit l (gate x y z).2.2) := by
  cases l <;> rfl

/-- Rounds use zero-based indices. -/
def send (b j : ℕ) (l : Bool) := 2*b+j+l.toNat

theorem short_ready (b j : ℕ) (l : Bool) (h : 1 ≤ j) :
    send b (j-1) l < send b j l := by
  unfold send
  omega

theorem long_ready (b j d : ℕ) (l k : Bool) (hd : 2 ≤ d) (h : d ≤ j) :
    send b (j-d) k < send b j l := by
  cases l <;> cases k <;> simp [send] <;> omega

theorem no_collision (b b' j : ℕ) (l k : Bool) :
    send b j l = send b' j k → b=b' ∧ l=k := by
  cases l <;> cases k <;> simp [send] <;> omega

theorem within_budget (b B j n : ℕ) (l : Bool) (hb : b < B) (hj : j+1 < n) :
    send b j l < 2*B+n-2 := by
  cases l <;> simp [send] <;> omega

theorem last_decode (b B j n : ℕ) (l : Bool) (hb : b < B) (hj : j < n) :
    send b j l ≤ 2*B+n-2 := by
  cases l <;> simp [send] <;> omega

end Binary
end CirculantLines

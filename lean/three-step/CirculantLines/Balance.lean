import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
/-!
Local identities for the routing construction.  Multiply the weights in
the paper by 6m, so all values, including the signed correction, are integers.
-/

namespace CirculantLines

def S (m : ℤ) := 4*m^2 - 7*m - 9
def P (m : ℤ) := 4*m^2 - 9*m - 1
def cap (m : ℤ) := 6*m*S m
def req (m : ℤ) := 6*m*P m
def lap (m : ℤ) := 2*(4*m^2 + 5*m - 3)
def before (m i h : ℤ) := if i < h then i + 3*m - h else i-h
def after (m i h : ℤ) := if i+h < 3*m then i+h else i+h-3*m

/-- The slot at index i of delay d carries the demand value when it wraps. -/
def bill (m d i : ℤ) := if i+d < 3*m then cap m else req m

def d (m i : ℤ) :=
  if i < m-1 then 2*i+3 else if i = m-1 then 2*m else
  if i < 2*m-1 then 2*m+1 else if i = 2*m-1 then 2*m else
  if i < 3*m-1 then 6*m-1-2*i else 0

def k (m i : ℤ) :=
  if i < m then (8*m-3)*(m-1-2*i)
  else if i < 2*m then -(m+3)-(8*m+6)*(2*m-1-i)
  else m+3+(8*m+6)*(i-2*m)

def back (m i : ℤ) := 6*m*(m-4)*d m i
def front (m i : ℤ) := bill m 1 i - (m-2)*lap m - back m i
def swap (m i : ℤ) := (m-4)*k m i
def left (m i : ℤ) := max 0 (swap m (after m i 1))
def right (m i : ℤ) := max 0 (-swap m (after m i m))
def centre (m i : ℤ) := front m i - left m i - right m i

theorem crossing (m i : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ i) (hi : i < 3*m) :
    d m i = (let a := min (i+1) (3*m-1-i)
             min 1 a + min (m-1) a + min (m+1) a) := by
  dsimp [d]
  split_ifs <;> omega

theorem pos_d (m i : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ i) (hi : i < 3*m-1) :
    0 < d m i := by
  unfold d
  split_ifs <;> omega

theorem wrap_d (m : ℤ) (hm : 5 ≤ m) : d m (3*m-1) = 0 := by
  unfold d
  split_ifs <;> omega

theorem params (m : ℤ) (hm : 5 ≤ m) :
    0 < P m ∧ 0 < S m ∧ S m - P m = 2*(m-4) ∧
    23*P m - 22*S m = (m-7)*(4*m-25) ∧
    22*S m ≤ 23*P m ∧ (22*S m = 23*P m ↔ m = 7) ∧ 0 < lap m := by
  unfold P S lap
  rcases show m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m by omega with h | h | h | h
  all_goals constructor
  all_goals first | (subst m; decide) | skip
  · nlinarith
  refine ⟨by nlinarith, by ring, by ring, by nlinarith, ?_, by nlinarith⟩
  constructor <;> intro he <;> nlinarith

def balanceL (m j : ℤ) :=
  front m (before m j 1) + front m (before m j (2*m+1)) +
  back m (before m j (m+1)) - swap m j + swap m (before m j (m+1))

def balanceH (m j : ℤ) :=
  front m (before m j m) + back m j + back m (before m j (2*m)) +
  2*lap m + swap m j - swap m (before m j (m-1))

set_option maxHeartbeats 4000000 in
theorem balances (m j : ℤ) (hm : 5 ≤ m) (lo : 0 ≤ j) (hi : j < 3*m) :
    balanceL m j = bill m (m-1) j ∧ balanceH m j = bill m (m+1) j := by
  have cases : j = 0 ∨ (1 ≤ j ∧ j ≤ m-2) ∨ j = m-1 ∨ j = m ∨
      (m+1 ≤ j ∧ j ≤ 2*m-2) ∨ j = 2*m-1 ∨ j = 2*m ∨
      (2*m+1 ≤ j ∧ j ≤ 3*m-2) ∨ j = 3*m-1 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h
  all_goals
    simp (disch := omega) only [balanceL,balanceH,front,back,swap,bill,before,
      d,k,lap,cap,req,P,S,ite_eq_left,ite_eq_right]
    constructor <;> first | ring1 | (subst j; ring1)
end CirculantLines

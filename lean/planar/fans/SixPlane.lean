import SixModel
import Drawing

/-! An integer drawing of the entire graph. O and Z are on the x-axis. Each group occupies
a wedge on the left and a wedge on the right of the line x = 18. -/
namespace SixFans
open ThreeFans

set_option maxRecDepth 65536
set_option maxHeartbeats 45000000

def positions (i : Nat) : List (Int × Int) :=
  let j : Int := 3 * (i : Int)
  -- In order A, B, C, D, L, R, U, V, Y.
  [(12, 2*(2*j+5)), (12, 2*(2*j+3)),
   (18, 3*(2*j+5)), (18, 3*(2*j+3)),
   (9, 3*(j+3)), (9, 3*(j+1)),
   (18, 6*(j+3)), (18, 6*(j+2)), (18, 6*(j+1))]

def drawing : Network :=
  {supply with
    coords := ((36,0) :: (0,0) :: (List.range 6).flatMap positions).toArray}

def near (u : Nat) : Bool := u == 1 || decide (u ≥ 2 ∧ (u-2)%9 ≥ 6)

theorem sides :
    (supply.links.all fun e => near e.u != near e.v) = true := by decide +kernel

theorem plane_checks : DrawingChecks drawing := by constructor <;> decide +kernel

#print axioms sides
#print axioms plane_checks
end SixFans

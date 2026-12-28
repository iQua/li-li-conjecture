import Subcubic344Data
import SubcubicCode
import SubcubicPacking

/-! Finite checks for the 344-vertex instance, reduced by the Lean kernel. -/

namespace Subcubic

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem counts344 :
    graph344.size = 344 ∧ graph344.physical.length = 472 ∧
    graph344.demand.length = 22 ∧ graph344.width = 1 := by decide +kernel

theorem geometry344 : graph344.geometry = true := by decide +kernel

theorem time344 : graph344.timeOK = true := by decide +kernel

theorem ports344 : graph344.boundaryRows = true := by decide +kernel

theorem rows344 : graph344.localRows = true := by decide +kernel

theorem dual344 : graph344.dual 4 = true := by decide +kernel

theorem packing344 : graph344.packingOK paths344 = true := by decide +kernel

end Subcubic

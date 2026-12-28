import Subcubic142Data
import SubcubicCode
import SubcubicPacking

/-! Finite checks for the 142-vertex instance, reduced by the Lean kernel. -/

namespace Subcubic

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem counts142 :
    graph142.size = 142 ∧ graph142.physical.length = 191 ∧
    graph142.demand.length = 11 ∧ graph142.width = 2 := by decide +kernel

theorem geometry142 : graph142.geometry = true := by decide +kernel

theorem time142 : graph142.timeOK = true := by decide +kernel

theorem ports142 : graph142.boundaryRows = true := by decide +kernel

theorem rows142 : graph142.localRows = true := by decide +kernel

theorem dual142 : graph142.dual 2 = true := by decide +kernel

theorem packing142 : graph142.packingOK paths142 = true := by decide +kernel

end Subcubic

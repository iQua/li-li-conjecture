import JobPlan

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace NineSites.Replay

def actualOrdinary : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem acceptOrdinary : regular actualOrdinary balancedBlocks skipRows = true := by native_decide

#print axioms acceptOrdinary
end NineSites.Replay

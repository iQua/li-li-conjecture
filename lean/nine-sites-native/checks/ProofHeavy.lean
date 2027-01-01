import JobPlan

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace NineSites.Replay

def actualHeavy : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem acceptHeavy : special actualHeavy slow true = true := by native_decide

#print axioms acceptHeavy
end NineSites.Replay

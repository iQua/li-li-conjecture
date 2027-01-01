import JobPlan

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace NineSites.Replay

def actualQuick : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem acceptQuick : special actualQuick standard false = true := by native_decide

#print axioms acceptQuick
end NineSites.Replay

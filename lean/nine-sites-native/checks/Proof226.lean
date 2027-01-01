import ReplayCPU

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
namespace NineSites.Replay

def actual226 : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem accept226 : special actual226 [226] true = true := by native_decide

#print axioms accept226
end NineSites.Replay

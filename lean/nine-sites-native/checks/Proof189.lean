import ReplayCPU

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
namespace NineSites.Replay

def actual189 : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem accept189 : special actual189 [189] true = true := by native_decide

#print axioms accept189
end NineSites.Replay

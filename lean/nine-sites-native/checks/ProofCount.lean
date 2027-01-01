import CountCPU
import ReplayCPU

namespace NineSites.Replay

def actualCount : Data := unpackPoints (include_str "inputs" / "points.dat")

theorem acceptCount : Count.check actualCount = true := by native_decide

#print axioms acceptCount
end NineSites.Replay

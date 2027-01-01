import KeySearch

namespace NineSites.Replay
def actualExtract : Data := unpackPoints (include_str "inputs" / "points.dat")
def actualTable : ByteArray := (include_str "inputs" / "table.dat").toUTF8

theorem acceptExtract : checkPoints actualExtract actualTable = true := by native_decide

#print axioms acceptExtract
end NineSites.Replay

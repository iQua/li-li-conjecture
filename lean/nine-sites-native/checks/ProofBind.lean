import AnchorCPU
namespace NineSites.Replay
def actualBind : Data := unpackPoints (include_str "inputs" / "points.dat")
def anchorTable : ByteArray := (include_str "inputs" / "table.dat").toUTF8

theorem acceptBind : Anchor.bind actualBind anchorTable = true := by native_decide
#print axioms acceptBind
end NineSites.Replay

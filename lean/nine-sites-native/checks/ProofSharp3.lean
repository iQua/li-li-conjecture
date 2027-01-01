import SharpCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay.Sharp

def table3 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers3 : ByteArray := (include_str "inputs" / "pay3750000.dat").toUTF8
def general3 : String := include_str "inputs" / "general.txt"
def signed3 : String := include_str "inputs" / "signed.txt"

theorem acceptSharp3 : region table3 3750000 5000000 offers3 general3 signed3 = true := by
  native_decide
#print axioms acceptSharp3
end NineSites.Replay.Sharp

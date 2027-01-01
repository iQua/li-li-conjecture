import SharpCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay.Sharp

def table0 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers0 : ByteArray := (include_str "inputs" / "pay0.dat").toUTF8
def general0 : String := include_str "inputs" / "general.txt"
def signed0 : String := include_str "inputs" / "signed.txt"

theorem acceptSharp0 : region table0 0 1250000 offers0 general0 signed0 = true := by
  native_decide
#print axioms acceptSharp0
end NineSites.Replay.Sharp

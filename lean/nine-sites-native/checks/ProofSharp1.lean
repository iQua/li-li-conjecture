import SharpCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay.Sharp

def table1 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers1 : ByteArray := (include_str "inputs" / "pay1250000.dat").toUTF8
def general1 : String := include_str "inputs" / "general.txt"
def signed1 : String := include_str "inputs" / "signed.txt"

theorem acceptSharp1 : region table1 1250000 2500000 offers1 general1 signed1 = true := by
  native_decide
#print axioms acceptSharp1
end NineSites.Replay.Sharp

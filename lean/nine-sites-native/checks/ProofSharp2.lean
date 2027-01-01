import SharpCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay.Sharp

def table2 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers2 : ByteArray := (include_str "inputs" / "pay2500000.dat").toUTF8
def general2 : String := include_str "inputs" / "general.txt"
def signed2 : String := include_str "inputs" / "signed.txt"

theorem acceptSharp2 : region table2 2500000 3750000 offers2 general2 signed2 = true := by
  native_decide
#print axioms acceptSharp2
end NineSites.Replay.Sharp

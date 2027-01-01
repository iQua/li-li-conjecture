import PriceCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay

def table5 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers5 : ByteArray := (include_str "inputs" / "pay6250000.dat").toUTF8
def general5 : String := include_str "inputs" / "general.txt"
def signed5 : String := include_str "inputs" / "signed.txt"

theorem acceptPay5 : Pay.region table5 6250000 7254923 offers5 general5 signed5 = true := by
  native_decide
#print axioms acceptPay5
end NineSites.Replay

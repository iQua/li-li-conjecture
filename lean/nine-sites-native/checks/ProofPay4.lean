import PriceCPU
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
namespace NineSites.Replay

def table4 : ByteArray := (include_str "inputs" / "table.dat").toUTF8
def offers4 : ByteArray := (include_str "inputs" / "pay5000000.dat").toUTF8
def general4 : String := include_str "inputs" / "general.txt"
def signed4 : String := include_str "inputs" / "signed.txt"

theorem acceptPay4 : Pay.region table4 5000000 6250000 offers4 general4 signed4 = true := by
  native_decide
#print axioms acceptPay4
end NineSites.Replay

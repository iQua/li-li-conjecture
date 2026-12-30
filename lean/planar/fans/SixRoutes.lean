import SixPathCheck
namespace SixFans

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem route0 : Checked low := by constructor <;> decide +kernel
theorem routeA : Checked sameA := by constructor <;> decide +kernel
theorem routeB : Checked sameB := by constructor <;> decide +kernel
theorem route1 : Checked high := by constructor <;> decide +kernel
theorem batch0 : Checked coded0 := by constructor <;> decide +kernel
theorem batchA : Checked codedA := by constructor <;> decide +kernel
theorem batchLast : Checked codedLast := by constructor <;> decide +kernel

#print axioms route0
#print axioms routeA
#print axioms routeB
#print axioms route1
#print axioms batch0
#print axioms batchA
#print axioms batchLast
end SixFans

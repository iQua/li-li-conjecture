import UnitDataData
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000
theorem terminals_nodup: (data.demands.toList.flatMap fun d => [d.src,d.dst]).Nodup := by decide +kernel
theorem terminal_degrees: ((data.demands.toList.flatMap fun d => [d.src,d.dst]).all fun v => (data.links.filter fun e => decide (e.u = v ∨ e.v = v)).length == 1) = true := by decide +kernel
theorem unit_bipartite: (data.links.all fun e => decide (e.cap = 1 ∧ ((e.u < 27 ∧ 27 ≤ e.v) ∨ (e.v < 27 ∧ 27 ≤ e.u)))) = true := by decide +kernel
#print axioms terminals_nodup
#print axioms terminal_degrees
#print axioms unit_bipartite
end ThreeFansUnit.Bipartite374

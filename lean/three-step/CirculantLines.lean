import CirculantLines.Rigidity
import CirculantLines.Rates
import CirculantLines.Paths
import CirculantLines.Reverse

/-! Public entry points for the exact routing formula, the unique minimum,
the sharp common denominator, support, reverse loads, price rigidity, gate identities
and the coding supremum in a fixed-schedule binary network model. -/

#print axioms CirculantLines.exact_rates
#print axioms CirculantLines.exact_routing
#print axioms CirculantLines.unique_minimum
#print axioms CirculantLines.price_rigidity
#print axioms CirculantLines.oriented_iff
#print axioms CirculantLines.no_reverse_long
#print axioms CirculantLines.reverse_short
#print axioms CirculantLines.sparse_minimum_packing
#print axioms CirculantLines.minimum_packing
#print axioms CirculantLines.exact_denominator
#print axioms CirculantLines.paths_iff_feasible
#print axioms CirculantLines.exact_path_routing
#print axioms CirculantLines.exact_path_denominator
#print axioms CirculantLines.sparse_path_denominator
#print axioms CirculantLines.gate_identity
#print axioms CirculantLines.fixed_gate_identity
#print axioms CirculantLines.Binary.binary_identity
#print axioms CirculantLines.Binary.causal
#print axioms CirculantLines.Binary.short_ready
#print axioms CirculantLines.Binary.long_ready
#print axioms CirculantLines.Binary.no_collision
#print axioms CirculantLines.Binary.within_budget
#print axioms CirculantLines.Binary.last_decode

#print axioms CirculantLines.Line.ternary_paired
#print axioms CirculantLines.port_lengths
#print axioms CirculantLines.port_wraps
#print axioms CirculantLines.Line.cut
#print axioms CirculantLines.Line.interleaved
#print axioms CirculantLines.Line.achieved
#print axioms CirculantLines.Line.coding_supremum

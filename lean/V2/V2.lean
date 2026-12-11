import V2.Bounds
import V2.CapacityCompletion
import V2.Core
import V2.Frames
import V2.GraphCompletion
import V2.MergeCode
import V2.Metric
import V2.PackingTransport
import V2.Relaxed165Capacity
import V2.Relaxed165Metric
import V2.Relaxed165MetricFixed
import V2.Relaxed165Primal
import V2.Relaxed165Scalar
import V2.Relaxed165Witness
import V2.Relaxed174
import V2.Relaxed174PackingLink
import V2.Relaxed174Primal
import V2.Relaxed174Scalar
import V2.Relaxed174Witness
import V2.Strict574
import V2.Strict574Checks
import V2.Strict574Geometry
import V2.Strict574GeometryLink
import V2.Strict574Primal
import V2.Strict574Scalar
import V2.Strict574Witness
import V2.StridedFrames
import V2.TypedRouting

/-!
Explicit finite witnesses of Section IV: the 574-, 174- and 165-vertex
networks, their binary-linear block codes, routing certificates, exact
fractional routing optima and coding capacities.

`lake build` in this directory checks every module below. Each module prints
the axiom dependencies of its main theorems.
-/

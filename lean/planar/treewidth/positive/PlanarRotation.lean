import Std

/-!
A finite orientable cellular embedding certificate expressed by rotation cycles
and face cycles. The two darts of the qth input edge are 2q and 2q+1.
The topological interpretation uses the standard rotation-system theorem.
-/
namespace PlanarV2

structure RotationData where
  vertexCount : Nat
  physical : List (Nat × Nat)
  edgeCount : Nat
  fastEndpoints : Nat → Nat × Nat
  faceCount : Nat
  vertexCycle : Nat → Array Nat
  vertexPosition : Nat → Nat
  vertexOffset : Nat → Nat
  faceCycle : Nat → Array Nat
  faceNumber : Nat → Nat
  facePosition : Nat → Nat
  faceOffset : Nat → Nat
  routeDart : Nat → Nat
  depth : Nat → Nat

namespace RotationData

def darts (r : RotationData) : Nat := 2 * r.edgeCount
def edge (r : RotationData) (d : Nat) : Nat × Nat := r.fastEndpoints (d / 2)
def mate (d : Nat) : Nat := if d % 2 = 0 then d+1 else d-1
def source (r : RotationData) (d : Nat) : Nat :=
  if d % 2 = 0 then (r.edge d).1 else (r.edge d).2
def target (r : RotationData) (d : Nat) : Nat := r.source (mate d)
def faceNext (r : RotationData) (d : Nat) : Nat :=
  let z := mate d
  let row := r.vertexCycle (r.source z)
  row.getD ((r.vertexPosition z + 1) % row.size) r.darts

def checksEdge (r : RotationData) (i : Nat) : Bool :=
  r.physical[i]? == some (r.fastEndpoints i)

def checksVertex (r : RotationData) (v : Nat) : Bool :=
  let row := r.vertexCycle v
  decide (0 < row.size) && (r.vertexOffset (v+1) == r.vertexOffset v + row.size)

def checksFace (r : RotationData) (f : Nat) : Bool :=
  let row := r.faceCycle f
  decide (0 < row.size) && (r.faceOffset (f+1) == r.faceOffset f + row.size)

def checksDart (r : RotationData) (d : Nat) : Bool :=
  let u := r.source d
  let v := r.target d
  let f := r.faceNumber d
  let row := r.faceCycle f
  let i := r.facePosition d
  decide (u < r.vertexCount ∧ v < r.vertexCount ∧ u ≠ v ∧ f < r.faceCount) &&
    ((r.vertexCycle u)[r.vertexPosition d]? == some d) &&
    (row[i]? == some d) &&
    (r.faceNext d == row.getD ((i+1)%row.size) r.darts)

def checksTree (r : RotationData) (v : Nat) : Bool :=
  if v = 0 then true else
    let d := r.routeDart v
    decide (d < r.darts ∧ r.source d = v ∧ r.target d < r.vertexCount ∧
      r.depth (r.target d) < r.depth v)

end RotationData

/--
The rotation and face arrays each have exactly one slot per dart by the
checked prefix offsets. Every dart has its own correctly labelled slot in
both arrays, so by cardinality these are partitions of the darts, and the
indices give their inverse maps. Faces use the successor rho ∘ mate.
The tree witness proves connectedness by strict descent to vertex zero.
Euler's equality certifies that the represented orientable surface has genus 0.
-/
structure SphericalRotation (r : RotationData) : Prop where
  nonempty : 0 < r.vertexCount
  size : r.edgeCount = r.physical.length
  euler : r.vertexCount + r.faceCount = r.edgeCount + 2
  vertexLimits : r.vertexOffset 0 = 0 ∧ r.vertexOffset r.vertexCount = r.darts
  faceLimits : r.faceOffset 0 = 0 ∧ r.faceOffset r.faceCount = r.darts
  checkedPhysicalEdges : ∀ i < r.edgeCount, r.checksEdge i = true
  vertexCycles : ∀ v < r.vertexCount, r.checksVertex v = true
  faceCycles : ∀ f < r.faceCount, r.checksFace f = true
  dartCover : ∀ d < r.darts, r.checksDart d = true
  connected : ∀ v < r.vertexCount, r.checksTree v = true

/-- Glue finite blocks of 16 checked rows using quotient and remainder. -/
theorem coverChecks {n blocks : Nat} (p : Nat → Bool) (bound : n ≤ blocks*16)
    (checked : ∀ (b : Fin blocks) (i : Fin 16),
      i.val + b.val*16 < n → p (i.val + b.val*16) = true) :
    ∀ j < n, p j = true := by
  intro j hj
  let b : Fin blocks := ⟨j/16, by omega⟩
  let i : Fin 16 := ⟨j%16, by omega⟩
  have eq : i.val + b.val * 16 = j := by dsimp [i,b]; omega
  have h := checked b i (by rwa [eq])
  rwa [eq] at h

end PlanarV2


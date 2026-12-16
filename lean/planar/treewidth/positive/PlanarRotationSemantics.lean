import PlanarRotation

namespace PlanarV2
open RotationData

/-- A walk in the underlying undirected graph of a declared rotation. -/
inductive InRootComponent (r : RotationData) : Nat → Prop where
  | root : InRootComponent r 0
  | step (d : Nat) : d < r.darts →
      InRootComponent r (r.target d) → InRootComponent r (r.source d)

theorem SphericalRotation.root_reachable {r : RotationData} (h : SphericalRotation r)
    {v : Nat} (hv : v < r.vertexCount) : InRootComponent r v := by
  have aux : ∀ b (v : Nat), r.depth v = b → v < r.vertexCount → InRootComponent r v := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro v hd hv
      by_cases hz : v = 0
      · subst v
        exact .root
      · have hc := h.connected v hv
        unfold checksTree at hc
        rw [ite_eq_right hz] at hc
        have hs := of_decide_eq_true hc
        rcases hs with ⟨hidx, hsrc, hdst, hdep⟩
        have ht := ih (r.depth (r.target (r.routeDart v))) (by omega)
          (r.target (r.routeDart v)) rfl hdst
        have he := InRootComponent.step (r.routeDart v) hidx ht
        rwa [hsrc] at he
  exact aux (r.depth v) v rfl hv

theorem SphericalRotation.dart_coverage {r : RotationData} (h : SphericalRotation r)
    {d : Nat} (hd : d < r.darts) :
    (r.vertexCycle (r.source d))[r.vertexPosition d]? = some d ∧
    (r.faceCycle (r.faceNumber d))[r.facePosition d]? = some d := by
  have h := h.dartCover d hd
  simp only [checksDart, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2,h.1.2⟩


/-- The checked offsets really are prefix sums of row lengths. -/
theorem offsets_are_counts (offset : Nat → Nat) (rowSize : Nat → Nat)
    (n : Nat) (hzero : offset 0 = 0)
    (step : ∀ i < n, offset (i+1) = offset i + rowSize i) :
    offset n = ((List.range n).map rowSize).sum := by
  have aux : ∀ i ≤ n, offset i = ((List.range i).map rowSize).sum := by
    intro i
    induction i with
    | zero => simpa using hzero
    | succ i ih =>
      intro hi
      rw [step i hi, List.range_succ, List.map_append, List.sum_append]
      rw [ih (by omega)]
      simp
  exact aux n (Nat.le_refl _)

theorem SphericalRotation.rotation_slot_count {r : RotationData} (h : SphericalRotation r) :
    ((List.range r.vertexCount).map (fun i => (r.vertexCycle i).size)).sum = r.darts := by
  have := offsets_are_counts r.vertexOffset (fun i => (r.vertexCycle i).size)
    r.vertexCount h.vertexLimits.1 (fun i hi => by
      have check := h.vertexCycles i hi
      simp only [checksVertex, Bool.and_eq_true, beq_iff_eq] at check
      exact check.2)
  rw [h.vertexLimits.2] at this
  exact this.symm

theorem SphericalRotation.face_slot_count {r : RotationData} (h : SphericalRotation r) :
    ((List.range r.faceCount).map (fun i => (r.faceCycle i).size)).sum = r.darts := by
  have := offsets_are_counts r.faceOffset (fun i => (r.faceCycle i).size)
    r.faceCount h.faceLimits.1 (fun i hi => by
      have check := h.faceCycles i hi
      simp only [checksFace, Bool.and_eq_true, beq_iff_eq] at check
      exact check.2)
  rw [h.faceLimits.2] at this
  exact this.symm

theorem SphericalRotation.unique_rotation_position {r : RotationData} (h : SphericalRotation r)
    {a b : Nat} (ha : a < r.darts) (hb : b < r.darts)
    (hs : r.source a = r.source b) (hp : r.vertexPosition a = r.vertexPosition b) :
    a = b := by
  have hu := (h.dart_coverage ha).1
  have hv := (h.dart_coverage hb).1
  rw [hs,hp,hv] at hu
  exact (Option.some.inj hu).symm

theorem SphericalRotation.unique_face_position {r : RotationData} (h : SphericalRotation r)
    {a b : Nat} (ha : a < r.darts) (hb : b < r.darts)
    (hs : r.faceNumber a = r.faceNumber b) (hp : r.facePosition a = r.facePosition b) :
    a = b := by
  have hu := (h.dart_coverage ha).2
  have hv := (h.dart_coverage hb).2
  rw [hs,hp,hv] at hu
  exact (Option.some.inj hu).symm

theorem SphericalRotation.correct_face_successor {r : RotationData} (h : SphericalRotation r)
    {d : Nat} (hd : d < r.darts) :
    r.faceNext d = (r.faceCycle (r.faceNumber d)).getD
      ((r.facePosition d+1) % (r.faceCycle (r.faceNumber d)).size) r.darts := by
  have h := h.dartCover d hd
  simp only [checksDart, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

end PlanarV2


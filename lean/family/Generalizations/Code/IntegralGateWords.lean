import Generalizations.Code.IntegralCodeCircuit

/-! Actual inverse words negate integer coefficients. Physical phase metadata is preserved. -/
namespace LiLi.Generalizations.Code.IntegralCodeCircuit

namespace Gate
variable {R : Type*}
def inverse (g : Gate R) : Gate R := {g with coefficient := -g.coefficient}
@[simp] theorem inverse_inverse (g : Gate R) : g.inverse.inverse = g := by
  cases g
  simp [inverse]
variable [DecidableEq R]
@[simp] theorem inverse_apply_apply (g : Gate R) (x : R → ℤ) :
    g.inverse.apply (g.apply x) = x := by
  funext r
  by_cases hr : r = g.target
  · subst r
    simp [apply, inverse, g.distinct]
  · simp [apply, inverse, hr]
end Gate

def inverseWord {R : Type*} (gs : List (Gate R)) : List (Gate R) :=
  gs.reverse.map Gate.inverse

@[simp] theorem inverseWord_cons {R : Type*} (g : Gate R) (gs : List (Gate R)) :
    inverseWord (g :: gs) = inverseWord gs ++ [g.inverse] := by simp [inverseWord]

theorem execute_inverse {R : Type*} [DecidableEq R] (gs : List (Gate R)) (x : R → ℤ) :
    Gate.execute (inverseWord gs) (Gate.execute gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [inverseWord_cons, Gate.execute_cons, Gate.execute_append, ih]
    exact g.inverse_apply_apply x

namespace Phase
variable {R E V : Type*}
def negate : Phase R E → Phase R E
  | .local gs => .local (gs.map Gate.inverse)
  | .cross gs => .cross (gs.map fun p => (p.1.inverse,p.2))
@[simp] theorem gates_negate (p : Phase R E) :
    p.negate.gates = p.gates.map Gate.inverse := by
  cases p <;> simp [negate, gates, List.map_map]
@[simp] theorem count_negate (p : Phase R E) :
    p.negate.crossCount = p.crossCount := by cases p <;> rfl

theorem valid_negate {host : R → V} {endpoint : E → Bool → V}
    {p : Phase R E} (hp : Valid host endpoint p) : Valid host endpoint p.negate := by
  cases p with
  | «local» gs =>
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact hp g' hg'
  | cross gs =>
    refine ⟨?_, ?_, ?_⟩
    · intro p hp'
      obtain ⟨p', hmem, rfl⟩ := List.mem_map.mp hp'
      exact hp.1 p' hmem
    · rw [List.pairwise_map]
      exact hp.2.1
    · simpa only [List.map_map, Function.comp_def] using hp.2.2
end Phase

def inversePhases {R E : Type*} (ps : List (Phase R E)) : List (Phase R E) :=
  (reversePhases ps).map Phase.negate

@[simp] theorem flatten_inversePhases {R E : Type*} (ps : List (Phase R E)) :
    flattenPhases (inversePhases ps) = inverseWord (flattenPhases ps) := by
  simp [inversePhases, inverseWord, flattenPhases, reversePhases, List.map_map,
    List.reverse_flatten, List.map_reverse, Function.comp_def]
@[simp] theorem count_inversePhases {R E : Type*} (ps : List (Phase R E)) :
    countCrossPhases (inversePhases ps) = countCrossPhases ps := by
  simp [inversePhases, countCrossPhases, reversePhases, List.map_map,
    List.map_reverse, Function.comp_def]

theorem valid_inversePhases {R E V : Type*} {host : R → V} {endpoint : E → Bool → V}
    {ps : List (Phase R E)} (hp : ∀ p ∈ ps, p.Valid host endpoint) :
    ∀ p ∈ inversePhases ps, p.Valid host endpoint := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact Phase.valid_negate (Phase.valid_reverse (hp r (List.mem_reverse.mp hr)))

#print axioms execute_inverse
#print axioms valid_inversePhases
end LiLi.Generalizations.Code.IntegralCodeCircuit

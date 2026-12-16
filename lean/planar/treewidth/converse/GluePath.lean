import Std

namespace WidthTwoV2.Glue

-- Paths list edges from the destination backwards to the root.
inductive Path {B : Type} (root : B) : B → List (B × B) → Prop
  | empty : Path root root []
  | step : Path root a es → Path root b ((a,b)::es)

def along {B X : Type} (link : B × B → X → X) : List (B × B) → X → X
  | [], x => x
  | e::es, x => along link es (link e x)

-- Changes of basis on a common shared vertex cancel on each link.
theorem link_stabilizes {B V X : Type} (Q R : B → X → X)
    (left : ∀ a x, R a (Q a x) = x)
    (base other : V → X) {a b : B} {v : V}
    (hₐ : Q a (base v) = other v) (hᵦ : Q b (base v) = other v) :
    R a (Q b (base v)) = base v := by
  rw [hᵦ, ←hₐ,left]

-- Telescoping used in the independent pair-specific root witness.
theorem telescopes {B X : Type} (Q R : B → X → X)
    (left : ∀ a x, R a (Q a x) = x) (right : ∀ a x, Q a (R a x) = x)
    {root b : B} {p : List (B × B)} (h : Path root b p) (z : X) :
    along (fun e x => R e.1 (Q e.2 x)) p z = R root (Q b z) := by
  induction h generalizing z with
  | empty => simp [along,left]
  | step _ ih => rw [along,ih,right]

def glued {B V X : Type} (p : B → List (B × B)) (link : B × B → X → X)
    (L : V → X) (a : B) (v : V) := along link (p a) (L v)

theorem shared_agree {B V X : Type} (p : B → List (B × B))
    (link : B × B → X → X) (L : V → X) {a b : B} {v : V}
    (e : p b = (a,b)::p a) (fix : link (a,b) (L v) = L v) :
    glued p link L a v = glued p link L b v := by
  simp [glued,e,along,fix]

-- Generic specialization; the two inputs are standard facts for polynomials
-- over an infinite field. The per-factor witnesses may all be different.
theorem common_specialization {P Y K : Type} (zeroP oneP : P) (zeroK : K)
    (mul : P → P → P) (eval : Y → P → K)
    (one_nz : oneP ≠ zeroP)
    (no_zero_mul : ∀ a b, a ≠ zeroP → b ≠ zeroP → mul a b ≠ zeroP)
    (eval_zero : ∀ x, eval x zeroP = zeroK)
    (eval_mul : ∀ x a b, eval x (mul a b) ≠ zeroK →
      eval x a ≠ zeroK ∧ eval x b ≠ zeroK)
    (polynomial_points : ∀ a, a ≠ zeroP → ∃ x, eval x a ≠ zeroK)
    (constraints : List P) (witness : ∀ p ∈ constraints, ∃ x, eval x p ≠ zeroK) :
    ∃ x, ∀ p ∈ constraints, eval x p ≠ zeroK := by
  have all_nz : ∀ p ∈ constraints, p ≠ zeroP := by
    intro p hp h
    obtain ⟨x,hx⟩ := witness p hp
    rw [h,eval_zero] at hx
    exact hx rfl
  have fold_nz (cs : List P) (hs : ∀ p ∈ cs, p ≠ zeroP) :
      cs.foldr mul oneP ≠ zeroP := by
    induction cs with
    | nil => exact one_nz
    | cons a as ih =>
        exact no_zero_mul _ _ (hs _ (by simp)) (ih (by
          intro p hp
          exact hs _ (List.mem_cons_of_mem _ hp)))
  have separate (x : Y) (cs : List P) (hs : eval x (cs.foldr mul oneP) ≠ zeroK) :
      ∀ p ∈ cs, eval x p ≠ zeroK := by
    induction cs with
    | nil => simp
    | cons a as ih =>
        obtain ⟨ha,ht⟩ := eval_mul x a (as.foldr mul oneP) hs
        intro p hp
        rcases List.mem_cons.mp hp with h|h
        · simpa [h] using ha
        · exact ih ht p h
  obtain ⟨x,hx⟩ := polynomial_points _ (fold_nz constraints all_nz)
  exact ⟨x,separate x constraints hx⟩

#print axioms shared_agree
#print axioms telescopes
#print axioms common_specialization
end WidthTwoV2.Glue

import GluePath

namespace WidthTwoV2.Glue

structure Reindex (A : Type) where
  fwd : A → A
  rev : A → A
  leftInv : ∀ a, rev (fwd a) = a
  rightInv : ∀ a, fwd (rev a) = a

variable {A B V : Type}

def links (Q : B → Reindex A) (e : B × B) (a : A) : A :=
  (Q e.1).rev ((Q e.2).fwd a)

def SharedFixed (member : B → V → Prop) (base : V → A → Bool)
    (L : B × B → A → A) : Prop :=
  ∀ a b v, member a v → member b v → ∀ i, base v (L (a,b) i) = base v i

-- If each local gauge sends the base supports onto the chosen witness supports,
-- then parent-child changes preserve the supports of all shared vertices.
theorem links_shared
    (member : B → V → Prop) (base witness : V → A → Bool) (Q : B → Reindex A)
    (congruent : ∀ b v, member b v → ∀ i, witness v ((Q b).fwd i) = base v i) :
    SharedFixed member base (links Q) := by
  intro a b v ha hb i
  rw [links, ← congruent a v ha, (Q a).rightInv, congruent b v hb]

theorem links_telescope (Q : B → Reindex A) {root b : B} {p : List (B × B)}
    (h : Path root b p) (i : A) :
    along (links Q) p i = (Q root).rev ((Q b).fwd i) :=
  telescopes (fun a => (Q a).fwd) (fun a => (Q a).rev)
    (fun a => (Q a).leftInv) (fun a => (Q a).rightInv) h i

theorem transformed_support
    (member : B → V → Prop) (base witness : V → A → Bool) (Q : B → Reindex A)
    (congruent : ∀ b v, member b v → ∀ i, witness v ((Q b).fwd i) = base v i)
    {root b : B} {p : List (B × B)} (hp : Path root b p)
    {v : V} (hv : member b v) (i : A) :
    witness v ((Q root).fwd (along (links Q) p i)) = base v i := by
  rw [links_telescope Q hp, (Q root).rightInv, congruent b v hv]

theorem transformed_equality (Q : B → Reindex A) {root b c : B}
    {p q : List (B × B)} (hp : Path root b p) (hq : Path root c q) (i j : A) :
    along (links Q) p i = along (links Q) q j ↔ (Q b).fwd i = (Q c).fwd j := by
  rw [links_telescope Q hp, links_telescope Q hq]
  constructor
  · intro h
    have hh := congrArg (Q root).fwd h
    simpa only [(Q root).rightInv] using hh
  · intro h
    exact congrArg (Q root).rev h

-- The zero-pattern formulation of shared-support stability used in the
-- actual multivariate-polynomial certificate.
def forbidden (member : B → V → Prop) (base : V → A → Bool)
    (a b : B) (i j : A) : Prop :=
  ∃ v, member a v ∧ member b v ∧ base v j = true ∧ base v i = false

theorem not_forbidden_diagonal (member : B → V → Prop) (base : V → A → Bool)
    (a b : B) (i : A) : ¬ forbidden member base a b i i := by
  rintro ⟨v,_,_,h₁,h₂⟩
  rw [h₁] at h₂
  cases h₂

theorem shared_forbids_selected_entries
    (member : B → V → Prop) (base : V → A → Bool)
    (L : B × B → A → A) (h : SharedFixed member base L)
    {a b : B} {i j : A} (hf : forbidden member base a b i j) : L (a,b) j ≠ i := by
  rintro rfl
  obtain ⟨v,ha,hb,hj,hi⟩ := hf
  rw [h a b v ha hb, hj] at hi
  cases hi

#print axioms links_shared
#print axioms transformed_support
#print axioms shared_forbids_selected_entries
end WidthTwoV2.Glue

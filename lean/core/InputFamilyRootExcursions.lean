import InputFamilyDistance

/-!
# Compressing actual root-copy excursions

The primitive-excursion hypothesis is local: one nonempty segment between
successive root-copy visits yields an actual outer adjacency and costs at
least b. This file constructs a genuine outer walk from an arbitrary simple
root-to-root walk; it does not assume the resulting outer walk or the final
product-distance inequality.
-/

namespace LiLi.InputFamilyRootExcursions

open SimpleGraph LiLi.InputFamilyDistance

def NoInternalRoot {X V : Type*} {G : SimpleGraph X} (root : V → X)
    {s t : V} (p : G.Walk (root s) (root t)) : Prop :=
  ∀ x ∈ p.support.tail.dropLast, ¬ ∃ v, x = root v

/-- Split at every actual visit to the root copy and concatenate the derived
outer edges. Support, simplicity, and exact costs are inherited from the input. -/
theorem compress_root_walk
    {X V Y : Type*} {G : SimpleGraph X} (outer : SimpleGraph V)
    (root : V → X) (hroot : Function.Injective root)
    (weight : X → X → ℕ) (f : X → Y) (supportGraph : SimpleGraph Y) (b : ℕ)
    (primitive : ∀ {s t : V} (p : G.Walk (root s) (root t)),
      p.IsPath → SupportedMap f supportGraph p → ¬ p.Nil → NoInternalRoot root p →
      outer.Adj s t ∧ b ≤ weightedLength weight p)
    {s t : V} (p : G.Walk (root s) (root t))
    (hp : p.IsPath) (hm : SupportedMap f supportGraph p) :
    ∃ q : outer.Walk s t, b * q.length ≤ weightedLength weight p := by
  suffices hs : ∀ n : ℕ, ∀ s t : V, ∀ p : G.Walk (root s) (root t),
      p.length = n → p.IsPath → SupportedMap f supportGraph p →
      ∃ q : outer.Walk s t, b * q.length ≤ weightedLength weight p by
    exact hs p.length s t p rfl hp hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t p hlen hp hm
    by_cases hnil : p.Nil
    · have hst : s = t := hroot hnil.eq
      subst t
      exact ⟨.nil, by simp⟩
    · obtain ⟨x, hfirst, tail, rfl⟩ := Walk.not_nil_iff.mp hnil
      obtain ⟨hit, first, rest, hhit, hsplit, havoid⟩ :=
        first_hit_split (fun x => ∃ v, x = root v) tail ⟨t,rfl⟩
      obtain ⟨a, rfl⟩ := hhit
      let pref : G.Walk (root s) (root a) := .cons hfirst first
      have heq : pref.append rest = .cons hfirst tail := by
        simp only [pref, Walk.cons_append, hsplit]
      have hpath : (pref.append rest).IsPath := by rw [heq]; exact hp
      have hmaps : SupportedMap f supportGraph pref ∧ SupportedMap f supportGraph rest := by
        constructor
        · intro dart hd
          apply hm dart
          rw [← heq, Walk.darts_append]
          exact List.mem_append_left _ hd
        · intro dart hd
          apply hm dart
          rw [← heq, Walk.darts_append]
          exact List.mem_append_right _ hd
      have hav : NoInternalRoot root pref := by
        simpa only [NoInternalRoot, pref, Walk.support_cons, List.tail_cons] using havoid
      obtain ⟨ha, hcostFirst⟩ := primitive pref hpath.of_append_left hmaps.1
        (by simp [pref]) hav
      have hlt : rest.length < n := by
        have heqlen := congrArg (fun q : G.Walk (root s) (root t) => q.length) heq
        simp only [Walk.length_append, pref, Walk.length_cons] at heqlen
        simp only [Walk.length_cons] at hlen
        omega
      obtain ⟨q, hq⟩ := ih rest.length hlt a t rest rfl hpath.of_append_right hmaps.2
      refine ⟨.cons ha q, ?_⟩
      have hcost : weightedLength weight (.cons hfirst tail) =
          weightedLength weight pref + weightedLength weight rest := by
        rw [← heq, weightedLength_append]
      rw [hcost]
      simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one]
      omega

/-- The outer distance bound now applies to the walk actually constructed above. -/
theorem root_distance_multiplication
    {X V Y : Type*} {G : SimpleGraph X} (outer : SimpleGraph V)
    (root : V → X) (hroot : Function.Injective root)
    (weight : X → X → ℕ) (f : X → Y) (supportGraph : SimpleGraph Y) (b₁ b₂ : ℕ)
    (primitive : ∀ {s t : V} (p : G.Walk (root s) (root t)),
      p.IsPath → SupportedMap f supportGraph p → ¬ p.Nil → NoInternalRoot root p →
      outer.Adj s t ∧ b₂ ≤ weightedLength weight p)
    {s t : V} (p : G.Walk (root s) (root t))
    (hp : p.IsPath) (hm : SupportedMap f supportGraph p)
    (hdistance : ∀ q : outer.Walk s t, b₁ ≤ q.length) :
    b₁ * b₂ ≤ weightedLength weight p := by
  obtain ⟨q,hq⟩ := compress_root_walk outer root hroot weight f supportGraph b₂ primitive p hp hm
  calc
    b₁ * b₂ = b₂ * b₁ := Nat.mul_comm _ _
    _ ≤ b₂ * q.length := Nat.mul_le_mul_left b₂ (hdistance q)
    _ ≤ weightedLength weight p := hq

#print axioms compress_root_walk
#print axioms root_distance_multiplication

end LiLi.InputFamilyRootExcursions

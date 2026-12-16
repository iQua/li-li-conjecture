import Mathlib.LinearAlgebra.Matrix.Rank

namespace WidthTwoV2.Subspaces

open Module

set_option linter.unusedSectionVars false

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

noncomputable def distance (N : Nat) (a b : Submodule K X) : Nat := N - finrank K (a ⊓ b : Submodule K X)

theorem distance_triangle (N : Nat) (a b c : Submodule K X)
    (ha : finrank K a = N) (hb : finrank K b = N) (hc : finrank K c = N) :
    distance N a c ≤ distance N a b + distance N b c := by
  have hs : (a ⊓ b) ⊔ (b ⊓ c) ≤ b := sup_le inf_le_right inf_le_left
  have hi : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have h₁ := Submodule.finrank_mono hs
  have h₂ := Submodule.finrank_mono hi
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (a ⊓ b) (b ⊓ c)
  have h₄ := Submodule.finrank_mono (inf_le_left : a ⊓ b ≤ a)
  have h₅ := Submodule.finrank_mono (inf_le_right : b ⊓ c ≤ c)
  unfold distance
  omega

theorem distance_eq_sum_minus (N : Nat) (a b : Submodule K X)
    (ha : finrank K a = N) (hb : finrank K b = N) :
    distance N a b = finrank K (a ⊔ b : Submodule K X) - N := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq a b
  have h₂ := Submodule.finrank_mono (inf_le_left : a ⊓ b ≤ a)
  unfold distance
  omega

-- An independent bridge to the predecessor rank-difference proof:
-- graph(L) and graph(M) intersect on the vectors in ker(L-M).
theorem graph_inter (f g : X →ₗ[K] X) :
    f.graph ⊓ g.graph = LinearMap.range ((LinearMap.id.prod f).domRestrict (f-g).ker) := by
  ext p
  constructor
  · intro h
    have hf : p.2 = f p.1 := (f.mem_graph_iff p).1 h.1
    have hg : p.2 = g p.1 := (g.mem_graph_iff p).1 h.2
    have hk : p.1 ∈ (f-g).ker := by
      rw [LinearMap.mem_ker,LinearMap.sub_apply,← hf,← hg,sub_self]
    exact ⟨⟨p.1,hk⟩, Prod.ext rfl hf.symm⟩
  · rintro ⟨⟨x,hx⟩,rfl⟩
    have hh : f x = g x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    exact ⟨rfl,hh⟩

theorem graph_finrank (f : X →ₗ[K] X) : finrank K f.graph = finrank K X := by
  rw [f.graph_eq_range_prod]
  apply LinearMap.finrank_range_of_inj
  intro x y h
  exact congrArg Prod.fst h

theorem graph_distance (f g : X →ₗ[K] X) :
    distance (finrank K X) f.graph g.graph = finrank K (LinearMap.range (f-g)) := by
  have hi : Function.Injective ((LinearMap.id.prod f).domRestrict (LinearMap.ker (f-g))) := by
    intro a b hab
    exact Subtype.ext (congrArg Prod.fst hab)
  have h := (f-g).finrank_range_add_finrank_ker
  unfold distance
  rw [graph_inter,LinearMap.finrank_range_of_inj hi]
  omega

#print axioms distance_triangle
#print axioms distance_eq_sum_minus
#print axioms graph_distance
end WidthTwoV2.Subspaces

import PlanarGap.Capacity

/-!
# The network with `m` fans

The construction of the paper for any number `m` of fans. A fan has the near vertices `U, V, Y` and
the far vertices `A, B, C, D, L, R`. The reflection of a fan exchanges `U, Y` and `A, B` and `C, D`
and `L, R`. We number such pairs by `false` and `true`:

* `N false = U`, `N true = Y`, `A false = A`, `A true = B`, `C false = C`, `C true = D`,
  `L false = L`, `L true = R`.
-/

open Finset

namespace PlanarGap

/-- The nine vertices of a fan. -/
inductive Kind
  | V
  | N (s : Bool)
  | A (s : Bool)
  | C (s : Bool)
  | L (s : Bool)
  deriving DecidableEq, Fintype

/-- The vertices: the hub `O`, the vertex `Z` and `m` fans. -/
inductive Vtx (m : ℕ)
  | O
  | Z
  | fan (i : Fin m) (k : Kind)
  deriving DecidableEq, Fintype

/-- The edges: `OZ`, and in every fan the edges `VO`, `NO`, `AZ`, `AN`, `AV`, `CN`, `CV`, `LZ`, `LN`,
where all except `VO` occur on both sides `s`. -/
inductive Edg (m : ℕ)
  | OZ
  | VO (i : Fin m)
  | NO (s : Bool) (i : Fin m)
  | AZ (s : Bool) (i : Fin m)
  | AN (s : Bool) (i : Fin m)
  | AV (s : Bool) (i : Fin m)
  | CN (s : Bool) (i : Fin m)
  | CV (s : Bool) (i : Fin m)
  | LZ (s : Bool) (i : Fin m)
  | LN (s : Bool) (i : Fin m)
  deriving DecidableEq, Fintype

/-- Two different fans. -/
abbrev Two (m : ℕ) := {e : Fin m × Fin m // e.1 ≠ e.2}

/-- The sessions of Table I.

* `list s k (i, j)`: from sender number `k` of fan `i` to `C s` in fan `j ≠ i`.
* `x s i`: from `A s` to the near vertex `N` on the other side.
* `vL s i`: from `L s` to `V`.
* `vC s i`: from `C s` to `L` on the other side.
* `ret s i`: from `C s` in fan `i` to `A s` in the next fan. -/
inductive Ses (m : ℕ)
  | list (s : Bool) (k : Fin 3) (e : Two m)
  | x (s : Bool) (i : Fin m)
  | vL (s : Bool) (i : Fin m)
  | vC (s : Bool) (i : Fin m)
  | ret (s : Bool) (i : Fin m)
  deriving DecidableEq, Fintype

variable {m : ℕ}

/-- The senders of the lists for `C s`: `A s`, `A` on the other side, and `L s`. For `s = false` they
are `A, B, L`, and for `s = true` they are `B, A, R`. -/
def sender (s : Bool) : Fin 3 → Kind
  | 0 => .A s
  | 1 => .A !s
  | 2 => .L s

/-- The network with `m` fans. -/
def fans (m : ℕ) : Net (Vtx m) (Edg m) where
  ends
    | .OZ => (.O, .Z)
    | .VO i => (.fan i .V, .O)
    | .NO s i => (.fan i (.N s), .O)
    | .AZ s i => (.fan i (.A s), .Z)
    | .AN s i => (.fan i (.A s), .fan i (.N s))
    | .AV s i => (.fan i (.A s), .fan i .V)
    | .CN s i => (.fan i (.C s), .fan i (.N s))
    | .CV s i => (.fan i (.C s), .fan i .V)
    | .LZ s i => (.fan i (.L s), .Z)
    | .LN s i => (.fan i (.L s), .fan i (.N s))

/-- The capacities. -/
def fanCap (m : ℕ) : Edg m → ℕ
  | .OZ => 6 * m * (m - 1) + 2
  | .VO _ => 6 * m - 1
  | .NO _ _ => 4
  | .AZ _ _ => 2 * m - 1
  | .AN _ _ => 1
  | .AV _ _ => 1
  | .CN _ _ => 1
  | .CV _ _ => 3 * m - 2
  | .LZ _ _ => m - 1
  | .LN _ _ => 2

/-- The sessions, with fan indices modulo `m`. -/
def fanSess (m : ℕ) [NeZero m] : Sess (Vtx m) (Ses m) where
  src
    | .list s k e => .fan e.1.1 (sender s k)
    | .x s i => .fan i (.A s)
    | .vL s i => .fan i (.L s)
    | .vC s i => .fan i (.C s)
    | .ret s i => .fan i (.C s)
  dst
    | .list s _ e => .fan e.1.2 (.C s)
    | .x s i => .fan i (.N !s)
    | .vL _ i => .fan i .V
    | .vC s i => .fan i (.L !s)
    | .ret s i => .fan (i + 1) (.A s)

/-! ### Sums over edges, pairs of fans and sessions -/

section sums
variable {M : Type} [AddCommMonoid M]

theorem sum_two (f : Fin m → Fin m → M) :
    ∑ e : Two m, f e.1.1 e.1.2 = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  rw [← Finset.sum_product', univ_product_univ, ← Finset.sum_filter]
  exact (Finset.sum_subtype (univ.filter fun e : Fin m × Fin m => e.1 ≠ e.2) (by simp)
    fun e => f e.1 e.2).symm

theorem sum_edges (f : Edg m → M) : ∑ e, f e = f .OZ + ∑ i, f (.VO i) + ∑ s, ∑ i, (f (.NO s i) +
    f (.AZ s i) + f (.AN s i) + f (.AV s i) + f (.CN s i) + f (.CV s i) + f (.LZ s i) +
    f (.LN s i)) := by
  let g : Unit ⊕ Fin m ⊕ (Fin 8 × Bool × Fin m) → Edg m := fun
    | .inl _ => .OZ
    | .inr (.inl i) => .VO i
    | .inr (.inr (0, s, i)) => .NO s i
    | .inr (.inr (1, s, i)) => .AZ s i
    | .inr (.inr (2, s, i)) => .AN s i
    | .inr (.inr (3, s, i)) => .AV s i
    | .inr (.inr (4, s, i)) => .CN s i
    | .inr (.inr (5, s, i)) => .CV s i
    | .inr (.inr (6, s, i)) => .LZ s i
    | .inr (.inr (7, s, i)) => .LN s i
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | i | ⟨a, s, i⟩) (_ | j | ⟨b, t, j⟩) h <;> (try fin_cases a) <;>
        (try fin_cases b) <;> simp_all [g]
    · rintro (_ | i | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩)
      exacts [⟨.inl (), rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr (0, s, i)), rfl⟩,
        ⟨.inr (.inr (1, s, i)), rfl⟩, ⟨.inr (.inr (2, s, i)), rfl⟩, ⟨.inr (.inr (3, s, i)), rfl⟩,
        ⟨.inr (.inr (4, s, i)), rfl⟩, ⟨.inr (.inr (5, s, i)), rfl⟩, ⟨.inr (.inr (6, s, i)), rfl⟩,
        ⟨.inr (.inr (7, s, i)), rfl⟩]
  rw [← Function.Bijective.sum_comp hg f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_eight, Finset.sum_add_distrib,
    univ_unique, sum_singleton, g]
  abel

theorem sum_ses (f : Ses m → M) : ∑ j, f j = ∑ s, ∑ k, ∑ e, f (.list s k e) +
    ∑ s, ∑ i, (f (.x s i) + f (.vL s i) + f (.vC s i) + f (.ret s i)) := by
  let g : (Bool × Fin 3 × Two m) ⊕ (Fin 4 × Bool × Fin m) → Ses m := fun
    | .inl (s, k, e) => .list s k e
    | .inr (0, s, i) => .x s i
    | .inr (1, s, i) => .vL s i
    | .inr (2, s, i) => .vC s i
    | .inr (3, s, i) => .ret s i
  have hg : Function.Bijective g := by
    constructor
    · rintro (⟨s, k, e⟩ | ⟨a, s, i⟩) (⟨t, l, e'⟩ | ⟨b, t, j⟩) h <;> (try fin_cases a) <;>
        (try fin_cases b) <;> simp_all [g]
    · rintro (⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩)
      exacts [⟨.inl (s, k, e), rfl⟩, ⟨.inr (0, s, i), rfl⟩, ⟨.inr (1, s, i), rfl⟩,
        ⟨.inr (2, s, i), rfl⟩, ⟨.inr (3, s, i), rfl⟩]
  rw [← Function.Bijective.sum_comp hg f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_four, Finset.sum_add_distrib, g]

end sums

/-- There are `m (m - 1)` ordered pairs of different fans. -/
theorem card_two : Fintype.card (Two m) = m * (m - 1) := by
  have h := sum_two (m := m) (M := ℕ) fun _ _ => 1
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [h]
  have : ∀ i : Fin m, (∑ j, if i ≠ j then 1 else 0) = m - 1 := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_ne,
      Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp

end PlanarGap

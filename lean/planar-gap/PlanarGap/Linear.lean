import PlanarGap.Rounds

/-!
# Codes with integer coefficients

A `Scheme` is a table of transmissions, each an integer combination of the messages, together with
certificates that senders and destinations can compute what they need. It gives a code over every
abelian group, and a linear code over every field.
-/

open Finset

namespace PlanarGap

/-! ### Integer combinations as lists -/

section
variable {A : Type} [AddCommGroup A]

/-- The combination `∑ z • f n` over the entries `(n, z)` of a list. -/
def dot (f : ℕ → A) (l : List (ℕ × ℤ)) : A := (l.map fun p => p.2 • f p.1).sum

/-- Total coefficient of `n`. -/
def coef (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun p => if p.1 = n then p.2 else 0).sum

/-- All total coefficients vanish. -/
def IsZero (l : List (ℕ × ℤ)) : Prop := ∀ p ∈ l, coef l p.1 = 0

instance (l : List (ℕ × ℤ)) : Decidable (IsZero l) := by unfold IsZero; infer_instance

/-- Scalar multiple of a list. -/
def scale (z : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.map fun p => (p.1, z * p.2)

theorem dot_append (f : ℕ → A) (l l' : List (ℕ × ℤ)) : dot f (l ++ l') = dot f l + dot f l' := by
  simp [dot]

theorem dot_scale (f : ℕ → A) (z : ℤ) (l : List (ℕ × ℤ)) : dot f (scale z l) = z • dot f l := by
  induction l with
  | nil => simp [dot, scale]
  | cons p l ih =>
    simp only [dot, scale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

theorem dot_eq_sum (f : ℕ → A) (s : Finset ℕ) : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, p.1 ∈ s) →
    dot f l = ∑ n ∈ s, coef l n • f n
  | [], _ => by simp [dot, coef]
  | p :: l, h => by
    have ih := dot_eq_sum f s l fun q hq => h q (List.mem_cons_of_mem _ hq)
    have e1 : dot f (p :: l) = p.2 • f p.1 + dot f l := by simp [dot]
    have e2 : ∀ n, coef (p :: l) n = (if p.1 = n then p.2 else 0) + coef l n := by simp [coef]
    rw [e1, ih]
    simp only [e2, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq, ite_eq_left (h p List.mem_cons_self)]

theorem dot_zero (f : ℕ → A) {l : List (ℕ × ℤ)} (h : IsZero l) : dot f l = 0 := by
  classical
  rw [dot_eq_sum f (l.map Prod.fst).toFinset l
    (fun p hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp))]
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  rw [h p hp, zero_smul]

theorem dot_congr {f g : ℕ → A} {l : List (ℕ × ℤ)} (h : ∀ p ∈ l, f p.1 = g p.1) :
    dot f l = dot g l := by
  unfold dot
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

/-- Replace the entries `(M + k, z)` by `z` times row `k`. -/
def expand (M : ℕ) (rows : List (List (ℕ × ℤ))) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.flatMap fun p => if p.1 < M then [p] else scale p.2 (rows.getD (p.1 - M) [])

theorem dot_expand (M : ℕ) (rows : List (List (ℕ × ℤ))) (f : ℕ → A) :
    ∀ l : List (ℕ × ℤ), dot f (expand M rows l) =
      dot (fun n => if n < M then f n else dot f (rows.getD (n - M) [])) l
  | [] => by simp [dot, expand]
  | p :: l => by
    have ih := dot_expand M rows f l
    have e1 : expand M rows (p :: l) =
        (if p.1 < M then [p] else scale p.2 (rows.getD (p.1 - M) [])) ++ expand M rows l := by
      simp [expand]
    have e2 : ∀ g : ℕ → A, dot g (p :: l) = p.2 • g p.1 + dot g l := by simp [dot]
    rw [e1, dot_append, ih, e2]
    congr 1
    split_ifs
    · simp [dot]
    · exact dot_scale _ _ _

end

/-! ### Schemes -/

/-- A table of transmissions with integer coefficients. Entry `(n, z)` of a certificate stands for
`z` times message `n` if `n < M`, and for `z` times the symbol of transmission `n - M` otherwise. -/
structure Scheme {V E : Type} (N : Net V E) {M : ℕ} (S : Sess V (Fin M)) (K : ℕ) where
  edge : Fin K → E
  tx : Fin K → V
  rx : Fin K → V
  stage : Fin K → ℕ
  rows : List (List (ℕ × ℤ))
  cert : Fin K → List (ℕ × ℤ)
  dec : Fin M → List (ℕ × ℤ)
  joins : ∀ i, N.Joins (edge i) (tx i) (rx i)
  cert_known : ∀ i, ∀ p ∈ cert i, (∃ m : Fin M, m.1 = p.1 ∧ S.src m = tx i) ∨
    ∃ k : Fin K, M + k.1 = p.1 ∧ rx k = tx i ∧ stage k < stage i
  cert_eq : ∀ i : Fin K, IsZero (rows.getD i [] ++ scale (-1) (expand M rows (cert i)))
  dec_known : ∀ m, ∀ p ∈ dec m, (∃ m' : Fin M, m'.1 = p.1 ∧ S.src m' = S.dst m) ∨
    ∃ k : Fin K, M + k.1 = p.1 ∧ rx k = S.dst m
  dec_eq : ∀ m : Fin M, IsZero ((m.1, 1) :: scale (-1) (expand M rows (dec m)))

namespace Scheme

variable {V E : Type} {N : Net V E} {M : ℕ} {S : Sess V (Fin M)} {K : ℕ} (P : Scheme N S K)
  {A : Type} [AddCommGroup A]

/-- The messages as a function on all numbers. -/
def ext (x : Sym (fun _ : Fin M => 1) → A) (n : ℕ) : A :=
  if h : n < M then x ⟨⟨n, h⟩, 0⟩ else 0

/-- The symbol of transmission `k`. -/
def symbol (x : Sym (fun _ : Fin M => 1) → A) (k : ℕ) : A := dot (ext x) (P.rows.getD k [])

theorem value_of_cert {l r : List (ℕ × ℤ)}
    (h : IsZero (r ++ scale (-1) (expand M P.rows l))) (x : Sym (fun _ : Fin M => 1) → A) :
    dot (ext x) r = dot (fun n => if n < M then ext x n else P.symbol x (n - M)) l := by
  have := dot_zero (ext x) h
  rw [dot_append, dot_scale, dot_expand, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero] at this
  exact this

/-- The code over the alphabet `A` that a scheme describes. It delivers one symbol per session. -/
def code (A : Type) [AddCommGroup A] : Code N S A (fun _ => 1) where
  ι := Fin K
  fin := inferInstance
  edge := P.edge
  tx := P.tx
  rx := P.rx
  joins := P.joins
  time := P.stage
  val := fun i x => P.symbol x i
  causal := by
    intro i x y hx hk
    show dot _ _ = dot _ _
    rw [P.value_of_cert (P.cert_eq i) x, P.value_of_cert (P.cert_eq i) y]
    refine dot_congr fun p hp => ?_
    rcases P.cert_known i p hp with ⟨m, h1, h2⟩ | ⟨k, h1, h2, h3⟩
    · simp only [← h1, m.2, ite_true, ext, dite_true]
      exact hx ⟨m, 0⟩ h2
    · have : ¬ p.1 < M := by omega
      simp only [this, ite_false]
      have e : p.1 - M = k := by omega
      rw [e]
      exact hk k h2 h3
  decode := by
    rintro ⟨m, l⟩ x y hx hk
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    have e : ∀ x : Sym (fun _ : Fin M => 1) → A, x ⟨m, 0⟩ = dot (ext x) [(m.1, 1)] := by
      intro x; simp [dot, ext]
    rw [e x, e y, P.value_of_cert (P.dec_eq m) x, P.value_of_cert (P.dec_eq m) y]
    refine dot_congr fun p hp => ?_
    rcases P.dec_known m p hp with ⟨m', h1, h2⟩ | ⟨k, h1, h2⟩
    · simp only [← h1, m'.2, ite_true, ext, dite_true]
      exact hx ⟨m', 0⟩ h2
    · have : ¬ p.1 < M := by omega
      simp only [this, ite_false]
      have e : p.1 - M = k := by omega
      rw [e]
      exact hk k h2

theorem dot_linear {F : Type} [Field F] (l : List (ℕ × ℤ)) :
    ∃ L : (Sym (fun _ : Fin M => 1) → F) →ₗ[F] F, ∀ x, dot (ext x) l = L x := by
  induction l with
  | nil => exact ⟨0, fun x => by simp [dot]⟩
  | cons p l ih =>
    obtain ⟨L, hL⟩ := ih
    have e2 : ∀ x : Sym (fun _ : Fin M => 1) → F,
        dot (ext x) (p :: l) = p.2 • ext x p.1 + dot (ext x) l := by simp [dot]
    by_cases h : p.1 < M
    · refine ⟨(p.2 : F) • LinearMap.proj ⟨⟨p.1, h⟩, 0⟩ + L, fun x => ?_⟩
      rw [e2, hL]
      simp [ext, h]
    · refine ⟨L, fun x => ?_⟩
      rw [e2, hL]
      simp [ext, h]

theorem code_linear (F : Type) [Field F] : (P.code F).IsLinear := fun _ => dot_linear _

theorem pipeline_linear (F : Type) [Field F] (n : ℕ) : ((P.code F).pipeline n).IsLinear := by
  rintro ⟨i, b⟩
  obtain ⟨L, hL⟩ := P.code_linear F i
  exact ⟨L.comp (LinearMap.funLeft F F fun m => ⟨m.1, finProdFinEquiv (m.2, b)⟩), fun x => hL _⟩

theorem count_code [DecidableEq E] (e : E) :
    (P.code A).count e = (univ.filter fun i => P.edge i = e).card := rfl

end Scheme

end PlanarGap

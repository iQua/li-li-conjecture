import UnitXor

namespace ThreeFansUnit
open Lean.Grind

abbrev ZRow := List (Nat × Int)

def zcoef (j : Nat) : ZRow → Int
  | [] => 0
  | (i,c)::r => (if i=j then c else 0) + zcoef j r

def zvalues {R : Type} [IntModule R] (f : Nat → R) : ZRow → R
  | [] => 0
  | (i,c)::r => c • f i + zvalues f r

def zdot {R : Type} [IntModule R] (a : Nat → Int) (x : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => a n • x n + zdot a x n

def zcomb (a : Nat → ZRow) (j : Nat) : ZRow → Int
  | [] => 0
  | (i,c)::r => c * zcoef j (a i) + zcomb a j r

private theorem zcoef_outside (r : ZRow) (j : Nat)
    (h : j ∉ r.map Prod.fst) : zcoef j r = 0 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    have h₀ : i ≠ j := by
      intro he
      subst i
      exact h (by simp)
    have h₁ : j ∉ xs.map Prod.fst := by
      intro he
      exact h (by simp [he])
    simp [zcoef,h₀,ih h₁]

private theorem zcomb_outside (a : Nat → ZRow) (j : Nat) (terms : ZRow)
    (h : j ∉ terms.flatMap (fun t => (a t.1).map Prod.fst)) : zcomb a j terms = 0 := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨i,c⟩
    have h₀ : j ∉ (a i).map Prod.fst := by
      intro he
      exact h (by simp [he])
    have h₁ : j ∉ terms.flatMap (fun t => (a t.1).map Prod.fst) := by
      intro he
      exact h (by simp [he])
    simp [zcomb,zcoef_outside _ _ h₀,ih h₁]

private theorem zdot_add {R : Type} [IntModule R] (a b : Nat → Int) (x : Nat → R) (n : Nat) :
    zdot (fun i => a i + b i) x n = zdot a x n + zdot b x n := by
  induction n with
  | zero => simp [zdot,AddCommMonoid.add_zero]
  | succ n ih =>
    simp only [zdot,IntModule.add_zsmul,ih]
    rw [AddCommMonoid.add_assoc (a n • x n) (b n • x n),
      AddCommMonoid.add_assoc (a n • x n) (zdot a x n),
      AddCommMonoid.add_left_comm (b n • x n) (zdot a x n)]

private theorem zdot_smul {R : Type} [IntModule R] (c : Int) (a : Nat → Int) (x : Nat → R) (n : Nat) :
    zdot (fun i => c * a i) x n = c • zdot a x n := by
  induction n with
  | zero => simp [zdot,IntModule.zsmul_zero]
  | succ n ih => simp only [zdot,IntModule.zsmul_add,IntModule.mul_zsmul,ih]

private theorem zdot_zero {R : Type} [IntModule R] (x : Nat → R) (n : Nat) :
    zdot (fun _ => 0) x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zdot,IntModule.zero_zsmul,AddCommMonoid.add_zero,ih]

private theorem zdot_basis {R : Type} [IntModule R] (x : Nat → R) (n i : Nat) :
    zdot (fun j => zcoef j [(i,1)]) x n = if i < n then x i else 0 := by
  induction n with
  | zero => simp [zdot]
  | succ n ih =>
    by_cases h : i = n
    · subst i
      rw [zdot,ih]
      simp [zcoef,IntModule.one_zsmul,AddCommMonoid.add_zero]
    · have hi : (i < n+1) = (i < n) := propext (by omega)
      rw [zdot,ih]
      simp [zcoef,h,hi,IntModule.zero_zsmul,AddCommMonoid.zero_add]

private theorem zdot_congr {R : Type} [IntModule R] (a b : Nat → Int) (x : Nat → R)
    (n : Nat) (h : ∀ j < n, a j = b j) : zdot a x n = zdot b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zdot,h n (Nat.lt_succ_self _),ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _)))]

private theorem zvalues_congr {R : Type} [IntModule R] (r : ZRow)
    (f g : Nat → R) (h : ∀ t ∈ r, f t.1 = g t.1) : zvalues f r = zvalues g r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    rcases t with ⟨i,c⟩
    rw [zvalues,zvalues,h (i,c) (by simp),ih (fun t ht => h t (by simp [ht]))]

private theorem zvalues_comb {R : Type} [IntModule R] (rows : Nat → ZRow) (terms : ZRow)
    (x : Nat → R) (n : Nat) :
    zvalues (fun i => zdot (fun j => zcoef j (rows i)) x n) terms =
       zdot (fun j => zcomb rows j terms) x n := by
  induction terms with
  | nil => simpa [zvalues,zcomb] using (zdot_zero x n).symm
  | cons t ts ih =>
    rcases t with ⟨i,c⟩
    rw [zvalues,ih]
    simp only [zcomb,zdot_add,zdot_smul]

structure SignedForms where
  args : Nat → ZRow
  spec : Nat → ZRow

def support (S : SignedForms) (i : Nat) :=
  (S.spec i).map Prod.fst ++ (S.args i).flatMap (fun t => (S.spec t.1).map Prod.fst)

def checkSignedRow (S : SignedForms) (i : Nat) : Bool :=
  (support S i).all fun j => decide (zcomb S.spec j (S.args i) = zcoef j (S.spec i))

def checkSignedRefs (G : Network) (S : SignedForms) (i : Nat) : Bool :=
  (S.args i).all fun p =>
    decide (p.1 < G.outputs ∧ (G.program p.1).dst = (G.program i).src ∧
      (G.program p.1).stage < (G.program i).stage)

structure SignedChecks (G : Network) (S : SignedForms) : Prop where
  inputs : (List.range G.inputs).all (fun i => decide (S.spec i = [(i,1)])) = true
  rows : (List.range G.size).all
    (fun i => if i < G.inputs then true else checkSignedRefs G S i && checkSignedRow S i) = true
  outputs : (List.range G.inputs).all
    (fun i => decide (S.spec (G.outputs+i) = [(i,1)])) = true

private theorem coeff_correct (S : SignedForms) (i : Nat) (h : checkSignedRow S i = true) :
    ∀ j, zcomb S.spec j (S.args i) = zcoef j (S.spec i) := by
  intro j
  by_cases hj : j ∈ support S i
  · exact _root_.of_decide_eq_true (List.all_eq_true.mp h j hj)
  · have h₀ : j ∉ (S.spec i).map Prod.fst := by
      intro hh
      exact hj (by simp [support,hh])
    have h₁ : j ∉ (S.args i).flatMap (fun t => (S.spec t.1).map Prod.fst) := by
      intro hh
      exact hj (by simp [support,hh])
    rw [zcoef_outside _ _ h₀,zcomb_outside _ _ _ h₁]

theorem signed_local (G : Network) (S : SignedForms) (H : SignedChecks G S)
    (i : Nat) (hl : G.inputs ≤ i) (hi : i < G.size) (b : Nat)
    (p : Nat×Int) (hp : p ∈ S.args i) :
    p.1 < G.outputs ∧ (G.program p.1).dst = (G.program i).src ∧
    timeAt G b p.1 < timeAt G b i := by
  have row := List.all_eq_true.mp H.rows i (List.mem_range.mpr hi)
  simp only [Nat.not_lt.mpr hl,ite_false,Bool.and_eq_true] at row
  have hh := _root_.of_decide_eq_true (List.all_eq_true.mp row.1 p hp)
  exact ⟨hh.1,hh.2.1,Nat.add_lt_add_left hh.2.2 b⟩

def runSigned {R : Type} [IntModule R] (G : Network) (S : SignedForms)
    (x : Nat → R) : Nat → Nat → R
  | 0,i => if i < G.inputs then x i else 0
  | t+1,i => if i < G.inputs then x i else zvalues (runSigned G S x t) (S.args i)

theorem runSigned_exact {R : Type} [IntModule R] (G : Network) (S : SignedForms)
    (B : CodeChecks G) (H : SignedChecks G S) (x : Nat → R) (t i : Nat)
    (hi : i < G.size) (ht : (G.program i).stage ≤ t) :
    runSigned G S x t i = zdot (fun j => zcoef j (S.spec i)) x G.inputs := by
  induction t generalizing i with
  | zero =>
    by_cases q : i < G.inputs
    · have hspec := _root_.of_decide_eq_true (List.all_eq_true.mp H.inputs i (List.mem_range.mpr q))
      simp [runSigned,q,hspec,zdot_basis]
    · have hui := checked G B i hi
      unfold checkGate at hui
      simp only [q,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hui
      have hstage := hui.1.1.1
      change 0 < (G.program i).stage at hstage
      omega
  | succ t ih =>
    by_cases q : i < G.inputs
    · have hspec := _root_.of_decide_eq_true (List.all_eq_true.mp H.inputs i (List.mem_range.mpr q))
      simp [runSigned,q,hspec,zdot_basis]
    · rw [runSigned,ite_eq_right q]
      have hrow := List.all_eq_true.mp H.rows i (List.mem_range.mpr hi)
      simp only [q,ite_false,Bool.and_eq_true] at hrow
      rw [zvalues_congr (S.args i) _ (fun p => zdot (fun j => zcoef j (S.spec p)) x G.inputs)]
      · rw [zvalues_comb]
        exact zdot_congr _ _ x G.inputs (fun j _ => coeff_correct S i hrow.2 j)
      · intro p hp
        have ha := signed_local G S H i (Nat.le_of_not_gt q) hi 0 p hp
        have hs := ha.2.2
        change 0 + (G.program p.1).stage < 0 + (G.program i).stage at hs
        exact ih p.1 (Nat.lt_of_lt_of_le ha.1 (Nat.le_add_right _ _)) (by omega)

theorem signed_recovery {R : Type} [IntModule R] (G : Network) (S : SignedForms)
    (B : CodeChecks G) (H : SignedChecks G S) (x : Nat → R) (i : Nat) (hi : i < G.inputs) :
    runSigned G S x (G.program (G.outputs+i)).stage (G.outputs+i) = x i := by
  have hspec := _root_.of_decide_eq_true (List.all_eq_true.mp H.outputs i (List.mem_range.mpr hi))
  rw [runSigned_exact G S B H x _ _ (by unfold Network.size; omega) (Nat.le_refl _)]
  simp [hspec,zdot_basis,hi]

#print axioms signed_local
#print axioms signed_recovery
end ThreeFansUnit

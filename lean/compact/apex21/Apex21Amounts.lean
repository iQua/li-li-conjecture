import Std

/-!
Finite sums for nonnegative path weights. Weak duality uses only ordered
addition, so it applies both to nonnegative reals and to multiples of a fixed unit.
-/

namespace Apex21

/-- The four-term identity follows from associativity and commutativity.
`le` is the weak order on amounts and `z` is the empty amount. -/
structure Amounts (W : Type) where
  z : W
  add : W → W → W
  le : W → W → Prop
  left : ∀ x, add z x = x
  right : ∀ x, add x z = x
  exchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  mono : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  bottom : ∀ x, le z x

namespace Amounts

variable {W A B : Type} (L : Amounts W)

def total (xs : List A) (f : A → W) : W :=
  (xs.map f).foldr L.add L.z

theorem nil (f : A → W) : L.total [] f = L.z := rfl
theorem cons (a : A) (as : List A) (f : A → W) :
    L.total (a :: as) f = L.add (f a) (L.total as f) := rfl

theorem total_congr (xs : List A) (f g : A → W) (h : ∀ a ∈ xs, f a = g a) :
    L.total xs f = L.total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_map (xs : List A) (f : A → B) (g : B → W) :
    L.total (xs.map f) g = L.total xs (fun x => g (f x)) := by
  simp [total, Function.comp_def]

theorem total_le (xs : List A) (f g : A → W) (h : ∀ a ∈ xs, L.le (f a) (g a)) :
    L.le (L.total xs f) (L.total xs g) := by
  induction xs with
  | nil => exact L.refl _
  | cons a xs ih =>
    apply L.mono (h a (by simp))
    exact ih (by intro x hx; exact h x (by simp [hx]))

theorem total_empty (xs : List A) : L.total xs (fun _ => L.z) = L.z := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cons, ih, L.left]

theorem total_add (xs : List A) (f g : A → W) :
    L.total xs (fun x => L.add (f x) (g x)) = L.add (L.total xs f) (L.total xs g) := by
  induction xs with
  | nil => exact (L.left _).symm
  | cons a xs ih => rw [cons, cons, cons, ih, L.exchange]

theorem swap (as : List A) (bs : List B) (f : A → B → W) :
    L.total as (fun a => L.total bs (f a)) =
    L.total bs (fun b => L.total as (fun a => f a b)) := by
  induction as with
  | nil => simp only [nil, total_empty]
  | cons a as ih =>
    simp only [cons, ih]
    exact (L.total_add bs (f a) (fun b => L.total as (fun x => f x b))).symm

def copies (n : Nat) (w : W) := L.total (List.range n) (fun _ => w)

theorem succ (n : Nat) (w : W) : L.copies (n+1) w = L.add w (L.copies n w) := by
  unfold copies total
  simp only [List.map_const', List.length_range, List.replicate_succ, List.foldr_cons]

theorem copies_mono {m n : Nat} (h : m ≤ n) (w : W) : L.le (L.copies m w) (L.copies n w) := by
  induction h with
  | refl => exact L.refl _
  | @step k _ ih =>
    rw [succ]
    apply L.trans ih
    have ha := L.mono (L.bottom w) (L.refl (L.copies k w))
    rwa [L.left] at ha

theorem copies_add (m n : Nat) (w : W) :
    L.copies (m+n) w = L.add (L.copies m w) (L.copies n w) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (L.left _).symm
  | succ m ih =>
    rw [Nat.succ_add, succ, succ, ih]
    have ha := L.exchange w (L.copies m w) L.z (L.copies n w)
    rw [L.left, L.right] at ha
    exact ha.symm

theorem copies_total (n : Nat) (xs : List A) (f : A → W) :
    L.copies n (L.total xs f) = L.total xs (fun a => L.copies n (f a)) :=
  L.swap (List.range n) xs (fun _ => f)

theorem copies_mul (m n : Nat) (w : W) :
    L.copies m (L.copies n w) = L.copies (m*n) w := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [succ, ih, Nat.succ_mul, Nat.add_comm, copies_add]

theorem copies_sum (xs : List A) (f : A → Nat) (w : W) :
    L.total xs (fun a => L.copies (f a) w) = L.copies (xs.map f).sum w := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cons, ih, List.map_cons, List.sum_cons, copies_add]

theorem repeat_le {a b : W} (n : Nat) (h : L.le a b) :
    L.le (L.copies n a) (L.copies n b) := by
  apply L.total_le
  exact fun _ _ => h

/-- Positive integer scaling reflects order, as for ordinary nonnegative weights. -/
def Unperforated : Prop :=
  ∀ (n : Nat) (a b : W), 0 < n → L.le (L.copies n a) (L.copies n b) → L.le a b

/-- A unit whose integer multiples have the usual strict order. -/
def Positive (u : W) : Prop :=
  ∀ m n : Nat, L.le (L.copies m u) (L.copies n u) → m ≤ n

def counts : Amounts Nat where
  z := 0
  add := (· + ·)
  le := (· ≤ ·)
  left := Nat.zero_add
  right := Nat.add_zero
  exchange := by intros; omega
  refl := Nat.le_refl
  trans := Nat.le_trans
  mono := Nat.add_le_add
  bottom := Nat.zero_le

theorem counted (m n : Nat) : counts.copies m n = m * n := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [succ, ih, Nat.succ_mul, Nat.add_comm]
    rfl

theorem countsUnperforated : counts.Unperforated := by
  intro m a b hm h
  rw [counted, counted] at h
  exact Nat.le_of_mul_le_mul_left h hm

theorem onePositive : counts.Positive 1 := by
  intro m n h
  rw [counted, counted, Nat.mul_one, Nat.mul_one] at h
  exact h

end Amounts

end Apex21

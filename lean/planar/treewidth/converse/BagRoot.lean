import Std

namespace WidthTwoV2.BagRoot

abbrev Pair := Bool × Bool

structure Column where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

def tally {α : Type} (test : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => (if test a then 1 else 0) + tally test as

theorem tally_append {α : Type} (test : α → Bool) (a b : List α) :
    tally test (a ++ b) = tally test a + tally test b := by
  induction a with
  | nil => simp [tally]
  | cons a as ih => simp [tally, ih, Nat.add_assoc]

theorem tally_replicate {α : Type} (test : α → Bool) (a : α) (n : Nat) :
    tally test (List.replicate n a) = if test a then n else 0 := by
  induction n with
  | zero => cases test a <;> rfl
  | succ n ih =>
      rw [List.replicate_succ, tally, ih]
      cases test a <;> simp <;> omega

def available : List Pair → Nat := tally (fun p => !p.1 && p.2)
def pairDistance : List Pair → Nat := tally (fun p => p.1 != p.2)
def xSize : List Pair → Nat := tally Prod.fst
def ySize : List Pair → Nat := tally Prod.snd
def zSize : List Column → Nat := tally Column.z
def xzDistance : List Column → Nat := tally (fun c => c.x != c.z)
def yzDistance : List Column → Nat := tally (fun c => c.y != c.z)

-- Choose the first p members of S_y \ S_x, leaving every other bit of S_x intact.
def upgrade : List Pair → Nat → List Column
  | [], _ => []
  | (false, true) :: ps, p + 1 => ⟨false, true, true⟩ :: upgrade ps p
  | (x, y) :: ps, p => ⟨x, y, x⟩ :: upgrade ps p

theorem available_balance (xs : List Pair) :
    2 * available xs + xSize xs = pairDistance xs + ySize xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      obtain ⟨x,y⟩ := b
      cases x <;> cases y <;>
        simp [available,pairDistance,xSize,ySize,tally] at ih ⊢ <;> omega

theorem upgrade_projection (xs : List Pair) (p : Nat) :
    (upgrade xs p).map (fun c => (c.x,c.y)) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
      obtain ⟨x,y⟩ := b
      cases x <;> cases y <;> cases p <;> simp [upgrade, ih]

theorem upgrade_counts (xs : List Pair) (p : Nat) (hp : p ≤ available xs) :
    zSize (upgrade xs p) = xSize xs + p ∧
    xzDistance (upgrade xs p) = p ∧
    yzDistance (upgrade xs p) + p = pairDistance xs := by
  induction xs generalizing p with
  | nil =>
      have : p = 0 := by simpa [available,tally] using hp
      subst p
      decide
  | cons b bs ih =>
      obtain ⟨x,y⟩ := b
      cases x <;> cases y <;> cases p <;>
        simp [upgrade,available,pairDistance,xSize,zSize,xzDistance,yzDistance,tally] at hp ⊢
      all_goals
        first
        | rcases ih _ (by simpa [available] using hp) with ⟨h₁,h₂,h₃⟩
          simp [pairDistance,xSize,zSize,xzDistance,yzDistance] at h₁ h₂ h₃
          omega
        | rename_i p
          rcases ih p (by simp [available]; omega) with ⟨h₁,h₂,h₃⟩
          simp [pairDistance,xSize,zSize,xzDistance,yzDistance] at h₁ h₂ h₃
          omega
        | rcases ih 0 (Nat.zero_le _) with ⟨h₁,h₂,h₃⟩
          simp [pairDistance,xSize,zSize,xzDistance,yzDistance] at h₁ h₂ h₃
          omega

def extend (xs : List Pair) (a p : Nat) : List Column :=
  upgrade xs p ++ List.replicate (a-p) ⟨false,false,true⟩

-- Local V2 extension, using the notation of Appendix A: a=d(x,z),
-- b=d(y,z), c=d(x,y). The two root distances give availability of p.
theorem extend_counts
    (xs : List Pair) (a b : Nat)
    (a_even : a % 2 = 0) (b_even : b % 2 = 0)
    (c_even : pairDistance xs % 2 = 0)
    (triangle₁ : b ≤ a + pairDistance xs)
    (triangle₂ : pairDistance xs ≤ a + b)
    (shortest : xSize xs + a ≤ ySize xs + b) :
    ∃ zs : List Column,
      zs.map (fun c => (c.x,c.y)) =
        xs ++ List.replicate (zs.length - xs.length) (false,false) ∧
      zSize zs = xSize xs + a ∧
      xzDistance zs = a ∧
      yzDistance zs = b := by
  let p := (a + pairDistance xs - b) / 2
  have eqp : a + pairDistance xs = b + 2*p := by dsimp [p]; omega
  have pa : p ≤ a := by omega
  have pv : p ≤ available xs := by
    have h := available_balance xs
    omega
  obtain ⟨zx,dx,dy⟩ := upgrade_counts xs p pv
  refine ⟨extend xs a p, ?_, ?_, ?_, ?_⟩
  · have hlen : (upgrade xs p).length = xs.length := by
      simpa using congrArg List.length (upgrade_projection xs p)
    simp [extend, upgrade_projection, hlen]
  · unfold extend zSize at *
    rw [tally_append,tally_replicate]
    change tally Column.z (upgrade xs p) + (a-p) = xSize xs + a
    omega
  · unfold extend xzDistance at *
    rw [tally_append,tally_replicate]
    change tally (fun c : Column => c.x != c.z) (upgrade xs p) + (a-p) = a
    omega
  · unfold extend yzDistance at *
    rw [tally_append,tally_replicate]
    change tally (fun c : Column => c.y != c.z) (upgrade xs p) + (a-p) = b
    omega

#print axioms available_balance
#print axioms upgrade_projection
#print axioms upgrade_counts
#print axioms extend_counts

end WidthTwoV2.BagRoot

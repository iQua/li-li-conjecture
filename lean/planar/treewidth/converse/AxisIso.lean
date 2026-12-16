import BagCongruence

namespace WidthTwoV2.BagRoot

inductive Role
  | first | second | third
  deriving DecidableEq

def Column.bit (c : Column) : Role → Bool
  | .first => c.x
  | .second => c.y
  | .third => c.z

def Axes : Nat → Type
  | 0 => Empty
  | n+1 => Bool ⊕ Axes n

def occupied : (cs : List Column) → Axes cs.length → Role → Bool
  | [], e, _ => nomatch e
  | c::_, .inl b, r => c.bit r == b
  | _::cs, .inr axis, r => occupied cs axis r

structure AxisIso (as bs : List Column) where
  forward : Axes as.length → Axes bs.length
  back : Axes bs.length → Axes as.length
  leftInv : ∀ i, back (forward i) = i
  rightInv : ∀ i, forward (back i) = i
  preserves : ∀ i r, occupied as i r = occupied bs (forward i) r

namespace AxisIso

def empty : AxisIso [] [] where
  forward := id
  back := id
  leftInv := fun _ => rfl
  rightInv := fun _ => rfl
  preserves := fun _ _ => rfl

def compose (a : AxisIso xs ys) (b : AxisIso ys zs) : AxisIso xs zs where
  forward := b.forward ∘ a.forward
  back := a.back ∘ b.back
  leftInv := fun i => by simp [b.leftInv,a.leftInv]
  rightInv := fun i => by simp [a.rightInv,b.rightInv]
  preserves := fun i r => by rw [a.preserves,b.preserves]; rfl

private def lift {n m : Nat} (f : Axes n → Axes m) : Axes (n+1) → Axes (m+1)
  | .inl b => .inl b
  | .inr a => .inr (f a)

def prepend (a : AxisIso xs ys) (c : Column) : AxisIso (c::xs) (c::ys) where
  forward := lift a.forward
  back := lift a.back
  leftInv := by
    intro i
    change Bool ⊕ Axes xs.length at i
    cases i with
    | inl b => rfl
    | inr a' => exact congrArg Sum.inr (a.leftInv a')
  rightInv := by
    intro i
    change Bool ⊕ Axes ys.length at i
    cases i with
    | inl b => rfl
    | inr a' => exact congrArg Sum.inr (a.rightInv a')
  preserves := by
    intro i r
    change Bool ⊕ Axes xs.length at i
    cases i with
    | inl b => rfl
    | inr a' => exact a.preserves a' r

private def flipFirst {n : Nat} : Axes (n+1) → Axes (n+1)
  | .inl b => .inl (!b)
  | .inr a => .inr a

def oneFlip (xs : List Column) (c : Column) : AxisIso (c::xs) ((invert c)::xs) where
  forward := flipFirst
  back := flipFirst
  leftInv := by
    intro i
    change Bool ⊕ Axes xs.length at i
    cases i with
    | inl b => cases b <;> rfl
    | inr a => rfl
  rightInv := by
    intro i
    change Bool ⊕ Axes xs.length at i
    cases i with
    | inl b => cases b <;> rfl
    | inr a => rfl
  preserves := by
    intro i r
    change Bool ⊕ Axes xs.length at i
    cases i with
    | inr a => rfl
    | inl b =>
        rcases c with ⟨x,y,z⟩
        cases r <;> cases b <;> cases x <;> cases y <;> cases z <;> rfl

private def swapFirst {n : Nat} : Axes (n+2) → Axes (n+2)
  | .inl b => .inr (.inl b)
  | .inr (.inl b) => .inl b
  | .inr (.inr a) => .inr (.inr a)

def oneSwap (xs : List Column) (c d : Column) : AxisIso (d::c::xs) (c::d::xs) where
  forward := swapFirst
  back := swapFirst
  leftInv := by
    intro i
    change Bool ⊕ (Bool ⊕ Axes xs.length) at i
    rcases i with a | (b | e) <;> rfl
  rightInv := by
    intro i
    change Bool ⊕ (Bool ⊕ Axes xs.length) at i
    rcases i with a | (b | e) <;> rfl
  preserves := by
    intro i r
    change Bool ⊕ (Bool ⊕ Axes xs.length) at i
    rcases i with a | (b | e) <;> rfl

theorem ofGauge (h : Gauge as bs) : Nonempty (AxisIso as bs) := by
  induction h with
  | nil => exact ⟨empty⟩
  | cons _ ih =>
      obtain ⟨iso⟩ := ih
      exact ⟨iso.prepend _⟩
  | flip => exact ⟨oneFlip _ _⟩
  | swap => exact ⟨oneSwap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨a⟩ := ih₁
      obtain ⟨b⟩ := ih₂
      exact ⟨a.compose b⟩

end AxisIso

theorem three_column_axis_iso (as bs : List Column) (hlen : as.length = bs.length)
    (hxy : xyDistance as = xyDistance bs) (hxz : xzDistance as = xzDistance bs)
    (hyz : yzDistance as = yzDistance bs) :
    Nonempty (AxisIso as bs) :=
  AxisIso.ofGauge (three_column_gauge as bs hlen hxy hxz hyz)

#print axioms three_column_axis_iso
end WidthTwoV2.BagRoot

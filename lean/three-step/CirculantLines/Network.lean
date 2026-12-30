import CirculantLines.Balance
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
An edge slot is indexed by (positive length, tail).  A wrap is a demand
from head to tail, with no supply capacity.  A load is represented by its
action on real test functions.  Walk and Routing below are inductive, so
each routing really is a finite nonnegative combination of finite walks.
-/
namespace CirculantLines

abbrev Pay := ℤ → ℤ → ℝ
abbrev Charge := Pay → ℝ

def good (m d : ℤ) : Prop := d = 1 ∨ d = m-1 ∨ d = m+1

def ix (m : ℤ) := Finset.Ico 0 (3*m)

theorem mem_ix {m i : ℤ} : i ∈ ix m ↔ 0 ≤ i ∧ i < 3*m := Finset.mem_Ico

theorem len {m d : ℤ} (hm : 3 ≤ m) (hd : good m d) : 0 < d ∧ d < 3*m := by
  unfold good at hd
  omega

inductive Walk (m : ℤ) : ℤ → ℤ → Charge → Prop
  | stay (v : ℤ) : Walk m v v (fun _ => 0)
  | forward {s i d : ℤ} {W : Charge} (w : Walk m s i W) (hd : good m d)
      (hi : 0 ≤ i) (he : i+d < 3*m) :
      Walk m s (i+d) (fun p => W p + p d i)
  | reverse {s i d : ℤ} {W : Charge} (w : Walk m s (i+d) W) (hd : good m d)
      (hi : 0 ≤ i) (he : i+d < 3*m) :
      Walk m s i (fun p => W p + p d i)

inductive Routing (m : ℤ) : Charge → Prop
  | zero : Routing m (fun _ => 0)
  | trip {i d : ℤ} {W : Charge} (hd : good m d) (hi : i ∈ ix m) (hw : 3*m ≤ i+d)
      (w : Walk m (i+d-3*m) i W) : Routing m (fun p => p d i + W p)
  | join {U V : Charge} (u : Routing m U) (v : Routing m V) :
      Routing m (fun p => U p + V p)
  | scale {U : Charge} (u : Routing m U) {a : ℝ} (ha : 0 ≤ a) :
      Routing m (fun p => a*U p)

/-- The weight on one physical edge or on one demand. -/
def probe (d i : ℤ) : Pay := fun e j => if e = d ∧ j = i then 1 else 0

def Feasible (m : ℤ) (r : ℝ) : Prop :=
  ∃ U, Routing m U ∧ ∀ d, good m d → ∀ i ∈ ix m,
    if i+d < 3*m then U (probe d i) ≤ 1 else r ≤ U (probe d i)

theorem Walk.concat {m a b c : ℤ} {U V : Charge} (h : Walk m a b U) (g : Walk m b c V) :
    Walk m a c (fun p => U p + V p) := by
  induction g with
  | stay => simpa using h
  | forward _ hd hi he ih =>
    simpa only [add_assoc] using Walk.forward ih hd hi he
  | reverse _ hd hi he ih =>
    simpa only [add_assoc] using Walk.reverse ih hd hi he

theorem Routing.total {m : ℤ} {α : Type} {s : Finset α} {f : α → Charge}
    (h : ∀ i ∈ s, Routing m (f i)) : Routing m (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Routing.zero (m := m))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).join
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def sumSlots (m : ℤ) (f : Pay) : ℝ :=
  ∑ i ∈ ix m, (f 1 i + f (m-1) i + f (m+1) i)

theorem sum_atom {m d i : ℤ} (hm : 3 ≤ m) (hd : good m d) (hi : i ∈ ix m)
    (p : Pay) : sumSlots m (fun e j => p e j * probe d i e j) = p d i := by
  unfold sumSlots
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold good at hd
    rcases hd with rfl|rfl|rfl <;> simp [probe] <;> split_ifs <;> first | omega | simp
  · intro j _ hji
    simp [probe,hji]

theorem sum_add (m : ℤ) (u v : Pay) :
    sumSlots m (fun e j => u e j + v e j) = sumSlots m u + sumSlots m v := by
  unfold sumSlots
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_scale (m : ℤ) (a : ℝ) (u : Pay) :
    sumSlots m (fun e j => a * u e j) = a * sumSlots m u := by
  unfold sumSlots
  simp only [Finset.mul_sum,mul_add]

theorem Walk.cost {m s t : ℤ} {U : Charge} (hm : 3 ≤ m) (w : Walk m s t U)
    (p : Pay) : sumSlots m (fun e j => p e j * U (probe e j)) = U p := by
  induction w with
  | stay => simp [sumSlots]
  | @forward i d W _ hd hi he ih | @reverse i d W _ hd hi he ih =>
    have hi' : i ∈ ix m := mem_ix.mpr ⟨hi,by have := len hm hd; omega⟩
    have eq : ∀ e j, probe e j d i = probe d i e j := by
      intros; simp [probe,eq_comm]
    simp only [mul_add,eq]
    rw [sum_add,ih,sum_atom hm hd hi' p]

theorem Routing.cost {m : ℤ} {U : Charge} (hm : 3 ≤ m) (h : Routing m U)
    (p : Pay) : sumSlots m (fun e j => p e j * U (probe e j)) = U p := by
  induction h with
  | zero => simp [sumSlots]
  | @trip i d W hd hi hw w =>
    have eq : ∀ e j, probe e j d i = probe d i e j := by
      intros; simp [probe,eq_comm]
    simp only [mul_add,eq]
    rw [sum_add,sum_atom hm hd hi p,w.cost hm p]
  | join _ _ hu hv => simp only [mul_add]; rw [sum_add,hu,hv]
  | @scale U hu a ha ih =>
    simp only [mul_left_comm _ a]
    rw [sum_scale,ih]

end CirculantLines

import SixModel

/-! The two positive traffic matrices in units of 1/13.
Each direction has its own explicit involution of the 168 sessions.
A match preserves the terminal, the price (hop count) and the weight. -/
namespace SixFans
open ThreeFans

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def original : List Nat := [18,19,20,21,23,24,44,45,46,47,49,50]

def exchange (out : Bool) (i : Nat) : Nat :=
  let moved := if out then List.range' 156 12 else List.range' 162 6 ++ List.range' 156 6
  ((original.zip moved).foldl fun z p =>
    if i = p.1 then p.2 else if i = p.2 then p.1 else z) i

def terminal (out : Bool) (i : Nat) : Nat :=
  let d := supply.demand i
  if out then d.src else d.dst

def agreement (out : Bool) (i : Nat) : Prop :=
  let j := exchange out i
  j < 168 ∧ exchange out j = i ∧ terminal out i = terminal out j ∧
  supply.price i = supply.price j ∧ wt 1 13 i = wt 12 13 j ∧
  0 < wt 1 13 i ∧ 0 < wt 12 13 i

instance (out : Bool) (i : Nat) : Decidable (agreement out i) := by
  unfold agreement
  infer_instance

theorem lists : (supply.ids.all fun i =>
    decide (agreement true i ∧ agreement false i)) = true := by decide +kernel

theorem matched (out : Bool) (i : Nat) (hi : i < 168) : agreement out i := by
  have both : agreement true i ∧ agreement false i :=
    of_decide_eq_true (List.all_eq_true.mp lists i (List.mem_range.mpr hi))
  cases out
  · exact both.2
  · exact both.1

theorem total :
    (supply.ids.map (wt 1 13)).sum = 2028 ∧
    (supply.ids.map (wt 12 13)).sum = 2028 ∧
    8*83*663 = 51*13*664 := by decide +kernel

#print axioms matched
#print axioms total
end SixFans

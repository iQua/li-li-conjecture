import SupplementRay
import NineSites.Assembly

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-!
# The six relations at the supplementary point

We need only the easy direction of the product description. A nonzero tangent
vector with nonnegative active slacks has a positive singleton coordinate, or
two positive coordinates on opposite sides of one of the six relations.
-/
namespace NineSites.Supplement.Fan
open Finset NineSites.Topo NineSites.Cone NineSites.Met NineSites.Mom

abbrev J := RowT 9
abbrev X := vecOf 9 point

def q0 : J := ⟨(0, 1, 2, true, true), by decide⟩
def q1 : J := ⟨(0, 1, 3, true, false), by decide⟩
def q2 : J := ⟨(0, 1, 4, true, true), by decide⟩
def q3 : J := ⟨(0, 2, 4, true, false), by decide⟩
def q4 : J := ⟨(1, 2, 4, true, false), by decide⟩
def q5 : J := ⟨(1, 3, 4, true, false), by decide⟩
def q6 : J := ⟨(2, 3, 4, false, true), by decide⟩
def q7 : J := ⟨(0, 1, 5, true, false), by decide⟩
def q8 : J := ⟨(1, 3, 5, true, true), by decide⟩
def q9 : J := ⟨(2, 4, 5, true, true), by decide⟩
def q10 : J := ⟨(0, 1, 6, true, true), by decide⟩
def q11 : J := ⟨(0, 2, 6, true, true), by decide⟩
def q12 : J := ⟨(1, 3, 6, true, false), by decide⟩
def q13 : J := ⟨(2, 3, 6, true, false), by decide⟩
def q14 : J := ⟨(2, 4, 6, true, false), by decide⟩
def q15 : J := ⟨(3, 4, 6, true, true), by decide⟩
def q16 : J := ⟨(1, 5, 6, true, false), by decide⟩
def q17 : J := ⟨(2, 5, 6, true, false), by decide⟩
def q18 : J := ⟨(3, 5, 6, false, true), by decide⟩
def q19 : J := ⟨(0, 1, 7, true, true), by decide⟩
def q20 : J := ⟨(0, 2, 7, true, true), by decide⟩
def q21 : J := ⟨(0, 3, 7, true, true), by decide⟩
def q22 : J := ⟨(1, 3, 7, true, true), by decide⟩
def q23 : J := ⟨(2, 4, 7, true, false), by decide⟩
def q24 : J := ⟨(3, 4, 7, true, false), by decide⟩
def q25 : J := ⟨(0, 6, 7, true, true), by decide⟩
def q26 : J := ⟨(2, 6, 7, false, false), by decide⟩
def q27 : J := ⟨(5, 6, 7, true, true), by decide⟩
def q28 : J := ⟨(0, 1, 8, true, false), by decide⟩
def q29 : J := ⟨(2, 4, 8, true, true), by decide⟩
def q30 : J := ⟨(3, 4, 8, true, true), by decide⟩
def q31 : J := ⟨(0, 5, 8, true, false), by decide⟩
def q32 : J := ⟨(1, 5, 8, true, false), by decide⟩
def q33 : J := ⟨(2, 5, 8, true, false), by decide⟩
def q34 : J := ⟨(3, 5, 8, false, true), by decide⟩
def q35 : J := ⟨(4, 5, 8, true, false), by decide⟩
def q36 : J := ⟨(5, 6, 8, true, true), by decide⟩
def q37 : J := ⟨(0, 7, 8, true, false), by decide⟩
def q38 : J := ⟨(3, 7, 8, false, true), by decide⟩
def q39 : J := ⟨(4, 7, 8, true, false), by decide⟩
def q40 : J := ⟨(5, 7, 8, false, true), by decide⟩
def q41 : J := ⟨(6, 7, 8, false, true), by decide⟩

structure Four where
  a : J
  b : J
  c : J
  d : J

def Four.labels (f : Four) := [f.a, f.b, f.c, f.d]

def Four.edges (f : Four) := [(f.a, f.c), (f.a, f.d), (f.b, f.c), (f.b, f.d)]

def Four.relation (f : Four) (v : J → ℝ) :=
  v f.a + v f.b = v f.c + v f.d

def groups : List Four :=
  [⟨q0, q4, q2, q3⟩,
   ⟨q1, q21, q19, q22⟩,
   ⟨q9, q35, q33, q29⟩,
   ⟨q40, q27, q41, q36⟩,
   ⟨q7, q31, q32, q28⟩,
   ⟨q6, q13, q15, q14⟩]

def singles : List J :=
  [q5, q8, q10, q11, q12, q16, q17, q18, q20, q23, q24, q25, q26, q30, q34, q37, q38, q39]

def labels := singles ++ groups.flatMap Four.labels
def edges := (singles.map fun q => (q, q)) ++ groups.flatMap Four.edges

theorem faceLabels : zset univ X = labels.toFinset := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · have ht : labels.all (fun q => ev point (enc q) == 0) = true := by decide +kernel
    intro q hq
    apply mem_zset.2
    refine ⟨mem_univ _, ?_⟩
    have h := beq_iff_eq.mp (List.all_eq_true.mp ht q (List.mem_toFinset.mp hq))
    rw [X, ← ev_enc, h, Int.cast_zero]
  · have hl : labels.Nodup := by decide +kernel
    rw [card_zset point, active, List.toFinset_card_of_nodup hl]
    decide +kernel

theorem relations {v : J → ℝ} (hv : v ∈ En 9) (f : Four) (hf : f ∈ groups) :
    f.relation v := by
  obtain ⟨t, r, _, rfl⟩ := mem_En.mp hv
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Four.relation, slack, rho, Mom.sg, q0, q4, q2, q3, q1, q21, q19, q22, q9, q35, q33, q29, q40, q27, q41, q36, q7, q31, q32, q28, q6, q13, q15, q14] <;> ring

def Positive (v : J → ℝ) (p : J × J) : Prop := 0 < v p.1 ∧ 0 < v p.2

theorem crossed {v : J → ℝ} {f : Four} (h : f.relation v)
    (hn : ∀ q : J, 0 ≤ v q) {q : J} (hq : q ∈ f.labels) (hp : 0 < v q) :
    ∃ p ∈ f.edges, Positive v p := by
  unfold Four.relation at h
  simp only [Four.labels, List.mem_cons, List.not_mem_nil, or_false] at hq
  have add : 0 < v f.a + v f.b := by
    rcases hq with rfl | rfl | rfl | rfl <;>
      linarith [hn f.a, hn f.b, hn f.c, hn f.d]
  have l : 0 < v f.a ∨ 0 < v f.b := by by_contra! hh; linarith
  have r : 0 < v f.c ∨ 0 < v f.d := by by_contra! hh; linarith
  rcases l with h1 | h1 <;> rcases r with h2 | h2
  · exact ⟨(f.a, f.c), by simp [Four.edges], h1, h2⟩
  · exact ⟨(f.a, f.d), by simp [Four.edges], h1, h2⟩
  · exact ⟨(f.b, f.c), by simp [Four.edges], h1, h2⟩
  · exact ⟨(f.b, f.d), by simp [Four.edges], h1, h2⟩

theorem findEdge {v : J → ℝ} (hv : Cone.Ray (En 9) univ v)
    (hn : Nbr (En 9) univ X v) : ∃ p ∈ edges, Positive v p := by
  obtain ⟨q, hq, hp⟩ := (extreme.tangent hv hn).ne
  have hpos := lt_of_le_of_ne (hv.nonneg q (mem_univ _)) hp.symm
  rw [faceLabels, List.mem_toFinset, labels, List.mem_append] at hq
  rcases hq with hq | hq
  · exact ⟨(q, q), List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩)), hpos, hpos⟩
  obtain ⟨f, hf, hh⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, h1, h2⟩ := crossed (relations hv.mem f hf)
    (fun j => hv.nonneg j (mem_univ j)) hh hpos
  exact ⟨p, List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨f, hf, h1⟩)), h2⟩

#print axioms findEdge
end NineSites.Supplement.Fan

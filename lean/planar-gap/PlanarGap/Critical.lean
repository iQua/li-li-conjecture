import PlanarGap.Slack

/-!
# Tight routing inequalities at the traffic breakpoint

The positive paths of starTable yield equalities on the edge lengths and session values.
For each edge, Data.criticalT gives a linear combination expressing its length in terms of
OZ (edge 51), U₁O (14) and U₂O (31). The kernel checks these 52 identities. One positive path
per session then fixes its value. Two alternative paths through O show that the cut
coefficients are nonnegative.
-/

namespace PlanarGap.Critical

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev E := Fin 52
abbrev V := Fin 29
abbrev J := Fin 60 ⊕ Fin 12
abbrev Row := J × List (E × V) × ℕ

/-- The two sets of nine vertices enclosed by the fan cuts. -/
def c1 (x : V) : Bool := decide (2 ≤ x.val ∧ x.val < 11)
def c2 (x : V) : Bool := decide (11 ≤ x.val ∧ x.val < 20)

def cross (S : V → Bool) (p : V × V) : ℕ := if S p.1 == S p.2 then 0 else 1

/-- Entries 0 through 51 index the edges. The next 72 entries index the sessions. -/
def sessionIndex : J → ℕ := Sum.elim Fin.val (fun j => 60+j.val)
def values (a : E → ℝ) (b : J → ℝ) (n : ℕ) : ℝ :=
  if h : n < 52 then a ⟨n,h⟩ else b (ses72 (n-52))
def pathForm (y : Row) : List (ℕ × ℤ) :=
  (52+sessionIndex y.1, -1) :: y.2.1.map fun x => (x.1.val,1)

def cert (e : E) := Data.criticalT.getD e.val (0, [])

/-- Subtract D times the length of e from its predicted value in the three coordinates. -/
def statement (e : E) (D : ℤ) : List (ℕ × ℤ) :=
  let u : ℤ := cross c1 (net.ends e)
  let v : ℤ := cross c2 (net.ends e)
  [(e.val, -D), (51, D * (1 - u - v)), (14, D * u), (31, D * v)]

set_option maxHeartbeats 24000000 in
theorem checks : ∀ e : E, 0 < (cert e).1 ∧
    IsZero (statement e (cert e).1 ++ expand 0 (starTable.map pathForm) (cert e).2) := by
  decide +kernel

theorem session_inverse : ∀ j : J, ses72 (sessionIndex j) = j := by decide +kernel

theorem values_edge (a : E → ℝ) (b : J → ℝ) (e : E) : values a b e.val = a e := by simp [values]

theorem values_session (a : E → ℝ) (b : J → ℝ) (j : J) : values a b (52+sessionIndex j) = b j := by
  simp [values, session_inverse]

theorem dot_edges (a : E → ℝ) (b : J → ℝ) (p : List (E × V)) :
    dot (values a b) (p.map fun x => (x.1.val, (1:ℤ))) = len a p := by
  induction p with
  | nil => simp [dot]
  | cons x p ih =>
    rw [len_cons, ← ih]
    simp [dot,values_edge]

theorem dot_path_form (a : E → ℝ) (b : J → ℝ) (y : Row) :
    dot (values a b) (pathForm y) = len a y.2.1 - b y.1 := by
  have h : dot (values a b) (pathForm y) = -b y.1 +
      dot (values a b) (y.2.1.map fun x => (x.1.val,1)) := by simp [pathForm,dot,values_session]
  rw [h, dot_edges]; ring

theorem tight_support {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight net exchange (fun e => cap e) (demand (634/681)) a b) :
    ∀ y ∈ starTable, len a y.2.1 = b y.1 := by
  obtain ⟨hv,_,r,hr,heq⟩ := ht
  have hf : r = 227 / 228 := by
    rw [hr.unique (flow_traffic (by norm_num) (by norm_num))]
    norm_num
  rw [hf] at heq
  have h := tight_paths hv carries_star.1 carries_star.2.1 carries_star.2.2 heq.le
  have pos : ∀ y ∈ starTable, 0 < y.2.2 := by decide +kernel
  intro y hy
  have hy' := h _ (List.mem_map_of_mem (f := fun z : Row =>
    (⟨z.1,z.2.1,z.2.2 / (1368 : ℝ)⟩ : Part V E J)) hy)
  have hD : (0 : ℝ) < 1368 := by norm_num
  have hz : 0 < (y.2.2 : ℝ) := Nat.cast_pos.mpr (pos y hy)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_right (div_pos hz hD).ne')

/-- Every tight edge length is the distance coefficient plus the coefficients of the cuts it crosses. -/
theorem edge_eq {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight net exchange (fun e => cap e) (demand (634/681)) a b)
    (e : E) : a e = a 51 + (cross c1 (net.ends e) : ℝ) * (a 14 - a 51) +
      (cross c2 (net.ends e) : ℝ) * (a 31 - a 51) := by
  obtain ⟨hp,hh⟩ := checks e
  have h := dot_zero (values a b) hh
  have gz : ∀ k, dot (values a b) ((starTable.map pathForm).getD k []) = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    cases hk : (starTable.map pathForm)[k]? with
    | none => simp [dot]
    | some z =>
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
      simp only [Option.getD_some]
      rw [dot_path_form,tight_support ht y hy,sub_self]
  rw [dot_append,dot_expand] at h
  simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,gz] at h
  have zero : ∀ L, dot (fun _ => (0:ℝ)) L = 0 := by intro L; simp [dot]
  rw [zero,add_zero] at h
  have m51 : values a b 51 = a 51 := rfl
  have m14 : values a b 14 = a 14 := rfl
  have m31 : values a b 31 = a 31 := rfl
  simp only [statement, dot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, zsmul_eq_mul, m51, m14, m31, values_edge] at h
  push_cast at h
  have hpos : 0 < ((cert e).1 : ℝ) := Nat.cast_pos.mpr hp
  apply mul_left_cancel₀ hpos.ne'
  linear_combination -h

def crossings (s : V → Bool) (p : List (E × V)) : ℕ :=
  (p.map fun t => cross s (net.ends t.1)).sum

/-- Choose a shortest path in the support for each pair. It crosses each of the two cuts
exactly once if the pair is separated, and otherwise stays on one side. -/
theorem representative : ∀ j : J, ∃ y ∈ starTable, y.1 = j ∧
    y.2.1.length = distN (exchange.src j) (exchange.dst j) ∧
    crossings c1 y.2.1 = cross c1 (exchange.src j, exchange.dst j) ∧
    crossings c2 y.2.1 = cross c2 (exchange.src j, exchange.dst j) := by
  decide +kernel

theorem path_eq {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight net exchange (fun e => cap e) (demand (634/681)) a b)
    (p : List (E × V)) :
    len a p = (p.length : ℝ) * a 51 +
      (crossings c1 p : ℝ) * (a 14 - a 51) + (crossings c2 p : ℝ) * (a 31 - a 51) := by
  induction p with
  | nil => simp [crossings]
  | cons x p ih =>
    rw [len_cons, ih, edge_eq ht x.1]
    simp only [List.length_cons, crossings, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem pair_eq {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight net exchange (fun e => cap e) (demand (634/681)) a b)
    (j : J) : b j = (distN (exchange.src j) (exchange.dst j) : ℝ) * a 51 +
      (cross c1 (exchange.src j, exchange.dst j) : ℝ) * (a 14 - a 51) +
      (cross c2 (exchange.src j, exchange.dst j) : ℝ) * (a 31 - a 51) := by
  obtain ⟨y, hy, rfl, hd, h1, h2⟩ := representative j
  rw [← tight_support ht y hy, path_eq ht, hd, h1, h2]

/-- Every tight inequality at the critical fraction has a nonnegative
    decomposition into the unweighted distance bound and the two fan cuts. -/
theorem critical_face {a : E → ℝ} {b : J → ℝ}
    (ht : IsTight net exchange (fun e => cap e) (demand (634/681)) a b) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      (∀ e, a e = x + (cross c1 (net.ends e):ℝ)*y + (cross c2 (net.ends e):ℝ)*z) ∧
      ∀ j, b j = (distN (exchange.src j) (exchange.dst j):ℝ) * x +
        (cross c1 (exchange.src j,exchange.dst j):ℝ)*y +
        (cross c2 (exchange.src j,exchange.dst j):ℝ)*z := by
  refine ⟨a 51, a 14 - a 51, a 31 - a 51, ht.1.1 51, ?_, ?_, edge_eq ht, pair_eq ht⟩
  -- Compare the retained session B → U with the alternative path B V O U.
  · have h := (isValid_iff.mp ht.1).2.2 (.inl 1) [(4,3),(15,0),(14,2)] (by decide +kernel)
    simp only [len_cons,len_nil, add_zero] at h
    rw [edge_eq ht 4,edge_eq ht 15,pair_eq ht (.inl 1)] at h
    change (3:ℕ) * (a 51) + ((0:ℕ):ℝ) * (a 14-a 51) + ((0:ℕ):ℝ) * (a 31-a 51) ≤
      a 51 + ((0:ℕ):ℝ) * (a 14-a 51) + ((0:ℕ):ℝ) * (a 31-a 51) +
      (a 51 + ((1:ℕ):ℝ) * (a 14-a 51) + ((0:ℕ):ℝ) * (a 31-a 51) + a 14) at h
    norm_num at h
    linarith
  · have h := (isValid_iff.mp ht.1).2.2 (.inl 7) [(21,12),(32,0),(31,11)] (by decide +kernel)
    simp only [len_cons,len_nil, add_zero] at h
    rw [edge_eq ht 21,edge_eq ht 32,pair_eq ht (.inl 7)] at h
    change (3:ℕ) * (a 51) + ((0:ℕ):ℝ) * (a 14-a 51) + ((0:ℕ):ℝ) * (a 31-a 51) ≤
      a 51 + ((0:ℕ):ℝ) * (a 14-a 51) + ((0:ℕ):ℝ) * (a 31-a 51) +
      (a 51 + ((0:ℕ):ℝ) * (a 14-a 51) + ((1:ℕ):ℝ) * (a 31-a 51) + a 31) at h
    norm_num at h
    linarith

end PlanarGap.Critical

import PlanarGap.FanRates

/-!
# The best routing for the network with `m` fans

As in the paper, some traffic avoids the hub on short paths ("bypasses"). The rest of the traffic at a
far vertex is spread over its edges in fixed proportions and goes through the hub.
-/

open Finset

namespace PlanarGap

/-! ### Sums of routings -/

section
variable {V E J : Type} {N : Net V E} {S : Sess V J} [DecidableEq E] [DecidableEq J]

theorem Routable.zero : Routable N S (fun _ => 0) (fun _ => 0) :=
  ⟨[], by simp, by simp [served], by simp [used]⟩

theorem Routable.add {C C' : E → ℝ} {z z' : J → ℝ} (h : Routable N S C z)
    (h' : Routable N S C' z') : Routable N S (fun e => C e + C' e) (fun j => z j + z' j) :=
  Routable.comb h h' zero_le_one zero_le_one (fun e => by simp) (fun j => by simp)

theorem Routable.smul {C : E → ℝ} {z : J → ℝ} (h : Routable N S C z) {a : ℝ} (ha : 0 ≤ a) :
    Routable N S (fun e => a * C e) (fun j => a * z j) :=
  Routable.comb h Routable.zero ha (le_refl 0) (fun e => by simp) (fun j => by simp)

theorem Routable.sum {ι : Type} (s : Finset ι) {C : ι → E → ℝ} {z : ι → J → ℝ}
    (h : ∀ i ∈ s, Routable N S (C i) (z i)) :
    Routable N S (fun e => ∑ i ∈ s, C i e) (fun j => ∑ i ∈ s, z i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Routable.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Number of times that `e` occurs in a list of edges. -/
def occ (l : List E) (e : E) : ℝ := (l.map fun x => if x = e then 1 else 0).sum

/-- One unit on a path. -/
theorem Routable.path {j : J} {p : List (E × V)} (h : N.IsPath (S.src j) p (S.dst j)) :
    Routable N S (occ (p.map Prod.fst)) (fun j' => if j = j' then 1 else 0) := by
  refine ⟨[⟨j, p, 1⟩], by simp [h], by simp [served], fun e => le_of_eq ?_⟩
  have : ∀ l : List E, ((l.count e : ℕ) : ℝ) = occ l e := by
    intro l
    induction l with
    | nil => simp [occ]
    | cons a l ih =>
      rw [List.count_cons, Nat.cast_add, ih]
      by_cases ha : a = e <;> simp [occ, ha, add_comm]
  simp only [used, load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
  exact this _

end

variable {m : ℕ}

/-! ### Traffic through the hub -/

/-- The first edge, the near vertex and the second edge on the way from a far vertex to `O`: through
`Z` (0), `N` (1) or `V` (2). Ways that do not exist are replaced by the way through `N`. -/
def arm (i : Fin m) : Kind → Fin 3 → Edg m × Vtx m × Edg m
  | .A s, 0 => (.AZ s i, .Z, .OZ)
  | .A s, 1 => (.AN s i, .fan i (.N s), .NO s i)
  | .A s, 2 => (.AV s i, .fan i .V, .VO i)
  | .C s, 0 => (.CN s i, .fan i (.N s), .NO s i)
  | .C s, 1 => (.CN s i, .fan i (.N s), .NO s i)
  | .C s, 2 => (.CV s i, .fan i .V, .VO i)
  | .L s, 0 => (.LZ s i, .Z, .OZ)
  | .L s, 1 => (.LN s i, .fan i (.N s), .NO s i)
  | .L s, 2 => (.LN s i, .fan i (.N s), .NO s i)
  | _, _ => (.OZ, .Z, .OZ)

/-- Load of one unit that a vertex sends to `O` (or receives from `O`), if a far vertex of kind `k`
spreads it in the proportions `w k`. -/
def toHub (w : Kind → Fin 3 → ℝ) : Vtx m → Edg m → ℝ
  | .O, _ => 0
  | .Z, e => occ [.OZ] e
  | .fan i .V, e => occ [.VO i] e
  | .fan i (.N s), e => occ [.NO s i] e
  | .fan i k, e => ∑ t, w k t * occ [(arm i k t).1, (arm i k t).2.2] e

/-- Proportions at the far vertices. -/
structure Split (w : Kind → Fin 3 → ℝ) : Prop where
  nonneg : ∀ k t, 0 ≤ w k t
  a : ∀ s, ∑ t, w (.A s) t = 1
  c : ∀ s, ∑ t, w (.C s) t = 1
  l : ∀ s, ∑ t, w (.L s) t = 1

theorem occ_append {E : Type} [DecidableEq E] (l l' : List E) (e : E) :
    occ (l ++ l') e = occ l e + occ l' e := by simp [occ]

variable [NeZero m]

/-- From a far vertex over the hub to another far vertex. -/
theorem hub_far {w : Kind → Fin 3 → ℝ} (h0 : ∀ k t, 0 ≤ w k t) {j : Ses m} {i i' : Fin m} {k k' : Kind}
    (h1 : ∑ t, w k t = 1) (h2 : ∑ t, w k' t = 1)
    (hp : ∀ t t', (fans m).IsPath ((fanSess m).src j)
      [((arm i k t).1, (arm i k t).2.1), ((arm i k t).2.2, .O),
        ((arm i' k' t').2.2, (arm i' k' t').2.1), ((arm i' k' t').1, (fanSess m).dst j)]
      ((fanSess m).dst j)) :
    Routable (fans m) (fanSess m) (fun e => (∑ t, w k t * occ [(arm i k t).1, (arm i k t).2.2] e) +
      ∑ t, w k' t * occ [(arm i' k' t).1, (arm i' k' t).2.2] e) (fun j' => if j = j' then 1 else 0) := by
  have h := Routable.sum (N := fans m) (S := fanSess m) (univ : Finset (Fin 3 × Fin 3))
    (fun t _ => (Routable.path (hp t.1 t.2)).smul (mul_nonneg (h0 k t.1) (h0 k' t.2)))
  refine h.mono (fun e => le_of_eq ?_) (fun j' => le_of_eq ?_)
  · rw [Fintype.sum_prod_type]
    have e1 : ∀ t t', w k t * w k' t' * occ (List.map Prod.fst
        [((arm i k t).1, (arm i k t).2.1), ((arm i k t).2.2, .O),
        ((arm i' k' t').2.2, (arm i' k' t').2.1), ((arm i' k' t').1, (fanSess m).dst j)]) e =
        w k' t' * (w k t * occ [(arm i k t).1, (arm i k t).2.2] e) +
        w k t * (w k' t' * occ [(arm i' k' t').1, (arm i' k' t').2.2] e) := by
      intro t t'
      simp only [occ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    simp only [e1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm, ← Finset.sum_mul_sum, h2, one_mul]
    · rw [← Finset.sum_mul_sum, h1, one_mul]
  · rw [Fintype.sum_prod_type]
    have e1 : ∀ t t', w k t * w k' t' * (if j = j' then (1 : ℝ) else 0) =
        w k t * (w k' t' * if j = j' then 1 else 0) := fun _ _ => by ring
    simp only [e1]
    rw [← Finset.sum_mul_sum, h1, one_mul, ← Finset.sum_mul, h2, one_mul]

/-- From a far vertex over the hub to a near vertex. -/
theorem hub_near {w : Kind → Fin 3 → ℝ} (h0 : ∀ k t, 0 ≤ w k t) {j : Ses m} {i : Fin m} {k : Kind}
    {e' : Edg m} (h1 : ∑ t, w k t = 1)
    (hp : ∀ t, (fans m).IsPath ((fanSess m).src j)
      [((arm i k t).1, (arm i k t).2.1), ((arm i k t).2.2, .O), (e', (fanSess m).dst j)]
      ((fanSess m).dst j)) :
    Routable (fans m) (fanSess m) (fun e => (∑ t, w k t * occ [(arm i k t).1, (arm i k t).2.2] e) +
      occ [e'] e) (fun j' => if j = j' then 1 else 0) := by
  have h := Routable.sum (N := fans m) (S := fanSess m) (univ : Finset (Fin 3))
    (fun t _ => (Routable.path (hp t)).smul (h0 k t))
  refine h.mono (fun e => le_of_eq ?_) (fun j' => le_of_eq ?_)
  · have e1 : ∀ t, w k t * occ (List.map Prod.fst [((arm i k t).1, (arm i k t).2.1),
        ((arm i k t).2.2, .O), (e', (fanSess m).dst j)]) e =
        w k t * occ [(arm i k t).1, (arm i k t).2.2] e + w k t * occ [e'] e := by
      intro t
      simp only [occ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    simp only [e1, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, h1, one_mul]
  · rw [← Finset.sum_mul, h1, one_mul]

/-- One unit of every session can go through the hub. -/
theorem hub_unit (hm : 2 ≤ m) {w : Kind → Fin 3 → ℝ} (hw : Split w) (j : Ses m) :
    Routable (fans m) (fanSess m)
      (fun e => toHub w ((fanSess m).src j) e + toHub w ((fanSess m).dst j) e)
      (fun j' => if j = j' then 1 else 0) := by
  rcases j with ⟨s, k, ⟨⟨i, j⟩, hij⟩⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
  · have hij' : i ≠ j := hij
    fin_cases k
    · exact hub_far (j := .list s 0 ⟨(i, j), hij⟩) (i := i) (i' := j) (k := .A s) (k' := .C s) hw.nonneg
        (hw.a s) (hw.c s) fun t t' => by
          fin_cases t <;> fin_cases t' <;>
            simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, sender, arm, hij']
    · exact hub_far (j := .list s 1 ⟨(i, j), hij⟩) (i := i) (i' := j) (k := .A !s) (k' := .C s) hw.nonneg
        (hw.a !s) (hw.c s) fun t t' => by
          fin_cases t <;> fin_cases t' <;>
            simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, sender, arm, hij']
    · exact hub_far (j := .list s 2 ⟨(i, j), hij⟩) (i := i) (i' := j) (k := .L s) (k' := .C s) hw.nonneg
        (hw.l s) (hw.c s) fun t t' => by
          fin_cases t <;> fin_cases t' <;>
            simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, sender, arm, hij']
  · exact hub_near (j := .x s i) (i := i) (k := .A s) (e' := .NO (!s) i) hw.nonneg (hw.a s) fun t => by
      fin_cases t <;> cases s <;>
        simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, arm]
  · exact hub_near (j := .vL s i) (i := i) (k := .L s) (e' := .VO i) hw.nonneg (hw.l s) fun t => by
      fin_cases t <;> cases s <;>
        simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, arm]
  · exact hub_far (j := .vC s i) (i := i) (i' := i) (k := .C s) (k' := .L !s) hw.nonneg
      (hw.c s) (hw.l !s) fun t t' => by
        fin_cases t <;> fin_cases t' <;> cases s <;>
          simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, arm]
  · have h2 := (fan_next hm i).symm
    exact hub_far (j := .ret s i) (i := i) (i' := i + 1) (k := .C s) (k' := .A s) hw.nonneg
      (hw.c s) (hw.a s) fun t t' => by
        fin_cases t <;> fin_cases t' <;>
          simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, arm, h2]

/-! ### Bypasses -/

/-- The five bypasses of the paper: the edges of `B V A U`, `B Z A U`, `B V C U` for the session from
`B` to `U`, and of `A' Z A V C`, `A' Z L U C` for the sessions from `A'` in another fan to `C`, and the
same paths after reflection. -/
theorem bypass_x (s : Bool) (i : Fin m) :
    Routable (fans m) (fanSess m) (occ [.AV (!s) i, .AV s i, .AN s i])
      (fun j' => if Ses.x (!s) i = j' then 1 else 0) ∧
    Routable (fans m) (fanSess m) (occ [.AZ (!s) i, .AZ s i, .AN s i])
      (fun j' => if Ses.x (!s) i = j' then 1 else 0) ∧
    Routable (fans m) (fanSess m) (occ [.AV (!s) i, .CV s i, .CN s i])
      (fun j' => if Ses.x (!s) i = j' then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Routable.path (N := fans m) (S := fanSess m) (j := .x (!s) i)
      (p := [(.AV (!s) i, .fan i .V), (.AV s i, .fan i (.A s)), (.AN s i, .fan i (.N s))]) (by
        cases s <;> simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess])
  · exact Routable.path (N := fans m) (S := fanSess m) (j := .x (!s) i)
      (p := [(.AZ (!s) i, .Z), (.AZ s i, .fan i (.A s)), (.AN s i, .fan i (.N s))]) (by
        cases s <;> simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess])
  · exact Routable.path (N := fans m) (S := fanSess m) (j := .x (!s) i)
      (p := [(.AV (!s) i, .fan i .V), (.CV s i, .fan i (.C s)), (.CN s i, .fan i (.N s))]) (by
        cases s <;> simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess])

theorem bypass_list (s : Bool) (e : Two m) :
    Routable (fans m) (fanSess m) (occ [.AZ s e.1.1, .AZ s e.1.2, .AV s e.1.2, .CV s e.1.2])
      (fun j' => if Ses.list s 0 e = j' then 1 else 0) ∧
    Routable (fans m) (fanSess m) (occ [.AZ s e.1.1, .LZ s e.1.2, .LN s e.1.2, .CN s e.1.2])
      (fun j' => if Ses.list s 0 e = j' then 1 else 0) := by
  obtain ⟨⟨i, j⟩, hij⟩ := e
  have hij' : i ≠ j := hij
  refine ⟨?_, ?_⟩
  · exact Routable.path (N := fans m) (S := fanSess m) (j := .list s 0 ⟨(i, j), hij⟩)
      (p := [(.AZ s i, .Z), (.AZ s j, .fan j (.A s)), (.AV s j, .fan j .V), (.CV s j, .fan j (.C s))])
      (by simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, sender, hij'])
  · exact Routable.path (N := fans m) (S := fanSess m) (j := .list s 0 ⟨(i, j), hij⟩)
      (p := [(.AZ s i, .Z), (.LZ s j, .fan j (.L s)), (.LN s j, .fan j (.N s)),
        (.CN s j, .fan j (.C s))])
      (by simp [Net.IsPath, Net.IsWalk, Net.Joins, verts, fans, fanSess, sender])

end PlanarGap

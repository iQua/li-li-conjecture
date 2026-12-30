import CirculantLines.Integral
import CirculantLines.Exact

/-!
A walk can be shortened to a simple path. The conversion below keeps the
endpoints and the coefficient of each trip. It therefore preserves integral
multiplicities and the bound on the number of weighted paths.
-/

namespace CirculantLines
noncomputable section

/-- The last index records precisely the vertices visited. Each step
must end at a fresh vertex and can use a physical edge in either direction. -/
inductive SimplePath (m : ℤ) : ℤ → ℤ → Charge → Finset ℤ → Prop
  | stay (s : ℤ) : SimplePath m s s (fun _ => 0) {s}
  | step {s a b i d : ℤ} {W : Charge} {seen : Finset ℤ}
      (path : SimplePath m s a W seen) (hd : good m d) (hi : 0 ≤ i)
      (he : i+d < 3*m) (dir : a = i ∧ b = i+d ∨ a = i+d ∧ b = i)
      (fresh : b ∉ seen) :
      SimplePath m s b (fun p => W p + p d i) (insert b seen)

theorem SimplePath.walk {m s t : ℤ} {W : Charge} {seen : Finset ℤ}
    (p : SimplePath m s t W seen) : Walk m s t W := by
  induction p with
  | stay => exact .stay _
  | step _ hd hi he dir _ ih =>
    rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .forward ih hd hi he
    · exact .reverse ih hd hi he

private def Below (U W : Charge) : Prop := ∀ d i, U (probe d i) ≤ W (probe d i)

private theorem Below.add_step {U W : Charge} (h : Below U W) (d i : ℤ) :
    Below U (fun p => W p + p d i) := by
  intro a j
  exact le_add_of_le_of_nonneg (h a j) (by unfold probe; split <;> norm_num)

private theorem SimplePath.initial {m s t : ℤ} {W : Charge} {seen : Finset ℤ}
    (p : SimplePath m s t W seen) (x : ℤ) (hx : x ∈ seen) :
    ∃ U T, SimplePath m s x U T ∧ Below U W := by
  induction p with
  | stay =>
    rw [Finset.mem_singleton] at hx
    subst x
    exact ⟨_,_,.stay _,fun _ _ => le_rfl⟩
  | @step a b i d W seen path hd hi he dir fresh ih =>
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨_,_,.step path hd hi he dir fresh,fun _ _ => le_rfl⟩
    · obtain ⟨U,T,hp,h⟩ := ih hx
      exact ⟨U,T,hp,h.add_step d i⟩

/-- If the next endpoint was visited before, keep only the initial segment
up to that vertex. Otherwise the new edge extends the simple path. -/
private theorem append_or_cut {m s a b i d : ℤ} {W : Charge}
    (h : ∃ U T, SimplePath m s a U T ∧ Below U W)
    (hd : good m d) (hi : 0 ≤ i) (he : i+d < 3*m)
    (dir : a = i ∧ b = i+d ∨ a = i+d ∧ b = i) :
    ∃ U T, SimplePath m s b U T ∧ Below U (fun p => W p + p d i) := by
  obtain ⟨U,T,path,sub⟩ := h
  by_cases hx : b ∈ T
  · obtain ⟨V,T',p,le⟩ := path.initial b hx
    exact ⟨V,T',p,fun e j => (le e j).trans (sub.add_step d i e j)⟩
  · exact ⟨_,_,.step path hd hi he dir hx,fun e j => add_le_add_left (sub e j) _⟩

theorem Walk.simplify {m s t : ℤ} {W : Charge} (w : Walk m s t W) :
    ∃ U T, SimplePath m s t U T ∧ ∀ d i, U (probe d i) ≤ W (probe d i) := by
  induction w with
  | stay => exact ⟨_,_,.stay _,fun _ _ => le_rfl⟩
  | forward _ hd hi he ih => exact append_or_cut ih hd hi he (.inl ⟨rfl,rfl⟩)
  | reverse _ hd hi he ih => exact append_or_cut ih hd hi he (.inr ⟨rfl,rfl⟩)

private theorem Walk.on_wrap {m s t d i : ℤ} {W : Charge} (w : Walk m s t W)
    (hw : 3*m ≤ i+d) : W (probe d i) = 0 := by
  induction w with
  | stay => rfl
  | @forward j a W _ _ _ he ih | @reverse j a W _ _ _ he ih =>
    have hz : probe d i a j = 0 := by
      simp [probe]
      omega
    simp only [ih,hz,zero_add]

/-- A sum of k weighted simple paths. The predicate on coefficients
specifies whether the multiplicities are real or integral. -/
inductive PathSum (m : ℤ) (allowed : ℝ → Prop) : Charge → ℤ → Prop
  | zero : PathSum m allowed (fun _ => 0) 0
  | trip {i d : ℤ} {W : Charge} {T : Finset ℤ} (hd : good m d)
      (hi : i ∈ ix m) (hw : 3*m ≤ i+d) (p : SimplePath m (i+d-3*m) i W T) :
      PathSum m allowed (fun p => p d i + W p) 1
  | join {U V : Charge} {k l : ℤ} (u : PathSum m allowed U k) (v : PathSum m allowed V l) :
      PathSum m allowed (fun p => U p + V p) (k+l)
  | scale {U : Charge} {k : ℤ} (u : PathSum m allowed U k) {a : ℝ} (ha : allowed a) :
      PathSum m allowed (fun p => a * U p) k

def integerWeight (a : ℝ) : Prop := ∃ z : ℤ, 0 ≤ z ∧ a = (z:ℝ)

theorem PathSum.routing {m k : ℤ} {U : Charge} (h : PathSum m (0 ≤ ·) U k) :
    Routing m U := by
  induction h with
  | zero => exact .zero
  | trip hd hi hw p => exact .trip hd hi hw p.walk
  | join _ _ ih ig => exact ih.join ig
  | scale _ ha ih => exact ih.scale ha

theorem PathSum.batch {m k : ℤ} {U : Charge} (h : PathSum m integerWeight U k) :
    Batch m U := by
  induction h with
  | zero => exact .zero
  | trip hd hi hw p => exact .trip hd hi hw p.walk
  | join _ _ ih ig => exact ih.join ig
  | scale _ ha ih =>
    obtain ⟨_,hz,rfl⟩ := ha
    exact ih.scale hz

private structure Shortens (m : ℤ) (V U : Charge) : Prop where
  loads : Below V U
  wraps : ∀ d i, 3*m ≤ i+d → V (probe d i) = U (probe d i)

private theorem Shortens.join {m : ℤ} {V U Y X : Charge}
    (h : Shortens m V U) (g : Shortens m Y X) :
    Shortens m (fun p => V p + Y p) (fun p => U p + X p) :=
  ⟨fun d i => add_le_add (h.loads d i) (g.loads d i),
    fun d i hw => congrArg₂ (· + ·) (h.wraps d i hw) (g.wraps d i hw)⟩

private theorem Shortens.scale {m : ℤ} {V U : Charge} {a : ℝ}
    (h : Shortens m V U) (ha : 0 ≤ a) :
    Shortens m (fun p => a * V p) (fun p => a * U p) :=
  ⟨fun d i => mul_le_mul_of_nonneg_left (h.loads d i) ha,
    fun d i hw => congrArg (a * ·) (h.wraps d i hw)⟩

private theorem Trip.simple {m : ℤ} {U : Charge} (t : Trip m U) (allowed : ℝ → Prop) :
    ∃ V, PathSum m allowed V 1 ∧ Shortens m V U := by
  cases t with
  | mk hd hi hw w =>
    obtain ⟨_,_,p,h⟩ := w.simplify
    refine ⟨_, .trip hd hi hw p, fun d i => add_le_add le_rfl (h d i), ?_⟩
    intro d i he
    simp only [p.walk.on_wrap he, w.on_wrap he]

private theorem Routing.simple {m : ℤ} {U : Charge} (u : Routing m U) :
    ∃ V k, PathSum m (0 ≤ ·) V k ∧ Shortens m V U := by
  induction u with
  | zero => exact ⟨_,_,.zero,fun _ _ => le_rfl,fun _ _ _ => rfl⟩
  | trip hd hi hw w =>
    obtain ⟨_,p,h⟩ := (Trip.mk hd hi hw w).simple (0 ≤ ·)
    exact ⟨_,_,p,h⟩
  | join _ _ ih ig =>
    obtain ⟨_,_,p,h⟩ := ih
    obtain ⟨_,_,q,g⟩ := ig
    exact ⟨_,_,p.join q,h.join g⟩
  | scale _ ha ih =>
    obtain ⟨_,_,p,h⟩ := ih
    exact ⟨_,_,p.scale ha,h.scale ha⟩

private theorem WalkCount.simple {m k : ℤ} {U : Charge} (u : WalkCount m U k) :
    ∃ V, PathSum m integerWeight V k ∧ Shortens m V U := by
  induction u with
  | zero => exact ⟨_,.zero,fun _ _ => le_rfl,fun _ _ _ => rfl⟩
  | @weight W a t ha =>
    obtain ⟨_,p,h⟩ := t.simple integerWeight
    have h' : (0:ℝ) ≤ a := by exact_mod_cast ha
    exact ⟨_,p.scale (a := (a:ℝ)) ⟨_,ha,rfl⟩,h.scale h'⟩
  | join _ _ ih ig =>
    obtain ⟨_,p,h⟩ := ih
    obtain ⟨_,q,g⟩ := ig
    exact ⟨_,p.join q,h.join g⟩

def PathFlow (m : ℤ) (allowed : ℝ → Prop) (C R : ℝ) (k : ℤ) : Prop :=
  ∃ V, PathSum m allowed V k ∧ ∀ d, good m d → ∀ i ∈ ix m,
    if i+d < 3*m then V (probe d i) ≤ C else R ≤ V (probe d i)

private theorem Shortens.transfer {m : ℤ} {V U : Charge} {C R : ℝ} (h : Shortens m V U)
    (bounds : ∀ d, good m d → ∀ i ∈ ix m,
      if i+d < 3*m then U (probe d i) ≤ C else R ≤ U (probe d i)) :
    ∀ d, good m d → ∀ i ∈ ix m,
      if i+d < 3*m then V (probe d i) ≤ C else R ≤ V (probe d i) := by
  intro d hd i hi
  have e := bounds d hd i hi
  split_ifs at e ⊢ with he
  · exact (h.loads d i).trans e
  · rwa [h.wraps d i (le_of_not_gt he)]

/-- Fractional routing with simple paths has exactly the same feasible rates. -/
theorem paths_iff_feasible {m : ℤ} {r : ℝ} :
    (∃ k, PathFlow m (0 ≤ ·) 1 r k) ↔ Feasible m r := by
  constructor
  · rintro ⟨_,U,u,bounds⟩
    exact ⟨U,u.routing,bounds⟩
  · rintro ⟨_,u,bounds⟩
    obtain ⟨V,k,p,h⟩ := u.simple
    exact ⟨k,V,p,h.transfer bounds⟩

theorem exact_path_routing {m : ℤ} (hm : 3 ≤ m) :
    (∃ k, PathFlow m (0 ≤ ·) 1 (rate m) k) ∧
    ∀ r : ℝ, (∃ k, PathFlow m (0 ≤ ·) 1 r k) → r ≤ rate m := by
  simp only [paths_iff_feasible]
  exact exact_routing hm

/-- A positive integer C admits an optimal integral path routing with
fewer than 12m weighted paths exactly when the minimum capacity divides C. -/
theorem sparse_path_denominator {m C : ℤ} (hm : 5 ≤ m) (hc : 0 < C) :
    (∃ k, k < 12*m ∧ PathFlow m integerWeight C ((C:ℝ) * P m / S m) k) ↔ minCap m ∣ C := by
  constructor
  · rintro ⟨_,_,U,u,bounds⟩
    exact (exact_denominator hm hc).mp ⟨U,u.batch,bounds⟩
  · rintro ⟨t,rfl⟩
    have ht : 0 ≤ t := (pos_of_mul_pos_right hc (Round.minCap_pos hm).le).le
    have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
    obtain ⟨_,k,u,hk,bounds⟩ := sparse_minimum_packing hm
    obtain ⟨_,p,h⟩ := u.simple
    refine ⟨k,hk,_,p.scale (a := (t:ℝ)) ⟨_,ht,rfl⟩,?_⟩
    intro d hd i hi
    have e := h.transfer bounds d hd i hi
    push_cast
    split_ifs at e ⊢
    · rw [mul_comm (minCap m:ℝ)]
      exact mul_le_mul_of_nonneg_left e ht'
    · rw [mul_comm (minCap m:ℝ),mul_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left e ht'

/-- The same necessity holds with no restriction on the number of paths. -/
theorem exact_path_denominator {m C : ℤ} (hm : 5 ≤ m) (hc : 0 < C) :
    (∃ k, PathFlow m integerWeight C ((C:ℝ) * P m / S m) k) ↔ minCap m ∣ C := by
  constructor
  · rintro ⟨_,U,u,bounds⟩
    exact (exact_denominator hm hc).mp ⟨U,u.batch,bounds⟩
  · intro h
    obtain ⟨k,_,p⟩ := (sparse_path_denominator hm hc).mpr h
    exact ⟨k,p⟩

end
end CirculantLines

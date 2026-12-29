import PlanarGap.Traffic
import PlanarGap.Tight

/-!
# Between the critical values only the distance bound is tight

The routings at the capacities `489 / 14` and 39 use so many paths that all edges have the same
length in every tight inequality. Hence every protocol that uses fewer transmissions than the sum of
its distances gives a gain on the whole interval.
-/

open Finset

namespace PlanarGap

/-- The paths of the two routings. -/
def allPaths : Table (Fin 29) (Fin 52) (Fin 60) := lowTable ++ topTable

/-- The length of a path minus the value of its session, as an integer combination of edge lengths
(entries below 52) and session values (entries from 52). -/
def form (y : Fin 60 × List (Fin 52 × Fin 29) × ℕ) : List (ℕ × ℤ) :=
  (52 + y.1.1, -1) :: y.2.1.map fun s => (s.1.1, 1)

/-- Edge lengths and session values as a function on all numbers. -/
def vals (a : Fin 52 → ℝ) (b : Fin 60 → ℝ) (n : ℕ) : ℝ :=
  if h : n < 52 then a ⟨n, h⟩ else if h : n - 52 < 60 then b ⟨n - 52, h⟩ else 0

theorem dot_path (a : Fin 52 → ℝ) (b : Fin 60 → ℝ) (p : List (Fin 52 × Fin 29)) :
    dot (vals a b) (p.map fun s => (s.1.1, 1)) = len a p := by
  induction p with
  | nil => simp [dot]
  | cons x p ih =>
    rw [len_cons, ← ih]
    simp [dot, vals]

theorem dot_form (a : Fin 52 → ℝ) (b : Fin 60 → ℝ) (y : Fin 60 × List (Fin 52 × Fin 29) × ℕ) :
    dot (vals a b) (form y) = len a y.2.1 - b y.1 := by
  have e : dot (vals a b) (form y) =
      -b y.1 + dot (vals a b) (y.2.1.map fun s => (s.1.1, 1)) := by
    simp [dot, form, vals]
  rw [e, dot_path]; ring

/-- The certificate for edge `e`. -/
def evenE (e : Fin 52) : ℕ × List (ℕ × ℤ) := Data.evenT.getD e (0, [])

theorem even_check : ∀ e : Fin 52, 0 < (evenE e).1 ∧
    IsZero ((e.1, -((evenE e).1 : ℤ)) :: (51, ((evenE e).1 : ℤ)) ::
      expand 0 (allPaths.map form) (evenE e).2) := by decide +kernel

/-- If all paths of the two routings have the lengths that belong to their sessions, then all edges
have the same length. -/
theorem even_lengths {a : Fin 52 → ℝ} {b : Fin 60 → ℝ}
    (h : ∀ y ∈ allPaths, len a y.2.1 = b y.1) (e : Fin 52) : a e = a oz := by
  obtain ⟨h1, h2⟩ := even_check e
  have h3 := dot_zero (vals a b) h2
  have e1 : ∀ x y l, dot (vals a b) (x :: y :: l) =
      x.2 • vals a b x.1 + (y.2 • vals a b y.1 + dot (vals a b) l) := by
    intro x y l; simp [dot]
  rw [e1, dot_expand] at h3
  have h4 : dot (fun n => if n < 0 then vals a b n else
      dot (vals a b) ((allPaths.map form).getD (n - 0) [])) (evenE e).2 = 0 := by
    have : ∀ n, dot (vals a b) ((allPaths.map form).getD n []) = 0 := by
      intro n
      rw [List.getD_eq_getElem?_getD]
      cases hn : (allPaths.map form)[n]? with
      | none => simp [dot]
      | some r =>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hn)
        simp only [Option.getD_some]
        rw [dot_form, h y hy, sub_self]
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, this]
    simp [dot]
  rw [h4] at h3
  have e2 : vals a b e.1 = a e := by simp [vals]
  have e3 : vals a b 51 = a oz := by simp [vals, oz]
  simp only [e2, e3, zsmul_eq_mul] at h3
  push_cast at h3
  have h5 : ((evenE e).1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have h6 : ((evenE e).1 : ℝ) * (a e - a oz) = 0 := by linarith
  have := (mul_eq_zero.mp h6).resolve_left h5
  linarith

theorem len_const (t : ℝ) (p : List (Fin 52 × Fin 29)) : len (fun _ => t) p = t * p.length := by
  induction p with
  | nil => simp
  | cons x p ih => rw [len_cons, ih]; push_cast [List.length_cons]; ring

theorem amounts_pos : ∀ y ∈ allPaths, 0 < y.2.2 := by decide +kernel

theorem low_shortest : ∀ j, ∃ y ∈ lowTable, y.1 = j ∧
    y.2.1.length = distN (sess.src j) (sess.dst j) := by decide +kernel

/-- Traffic on a path of a table forces the length of the path. -/
theorem table_paths {J : Type} {a : Fin 52 → ℝ} {b : J → ℝ} {D : ℕ} (hD : 0 < D) {α : ℝ} (hα : 0 < α)
    {f : Fin 60 → J} {l : Table (Fin 29) (Fin 52) (Fin 60)} (hl : ∀ y ∈ l, 0 < y.2.2)
    {R : List (Part (Fin 29) (Fin 52) J)}
    (hR : ∀ y ∈ l, (⟨f y.1, y.2.1, α * (y.2.2 / D)⟩ : Part (Fin 29) (Fin 52) J) ∈ R)
    (h : ∀ x ∈ R, (len a x.path - b x.sess) * x.amount = 0) :
    ∀ y ∈ l, len a y.2.1 = b (f y.1) := by
  intro y hy
  have h1 := h _ (hR y hy)
  have h2 : (0 : ℝ) < y.2.2 := by exact_mod_cast hl y hy
  have h3 : (0 : ℝ) < D := by exact_mod_cast hD
  have := (mul_eq_zero.mp h1).resolve_right (mul_pos hα (div_pos h2 h3)).ne'
  linarith

/-- The value that the distance bound gives to a tight inequality. -/
theorem conclude {a : Fin 52 → ℝ} {b : Fin 60 → ℝ} (h : ∀ y ∈ allPaths, len a y.2.1 = b y.1) :
    (∀ e, a e = a oz) ∧ ∀ j, b j = a oz * distN (sess.src j) (sess.dst j) := by
  have h1 := even_lengths h
  refine ⟨h1, fun j => ?_⟩
  obtain ⟨y, hy, rfl, h2⟩ := low_shortest j
  have h3 := h y (List.mem_append_left _ hy)
  have h4 : a = fun _ => a oz := funext h1
  rw [h4, len_const] at h3
  rw [← h3, h2]

/-- For `489 / 14 < c < 39`, every tight inequality is a multiple of the distance bound. -/
theorem only_distance {c : ℝ} (h1 : 489 / 14 < c) (h2 : c < 39) {a : Fin 52 → ℝ} {b : Fin 60 → ℝ}
    (h : IsTight net sess (capOZ c) 1 a b) :
    ∃ t, 0 < t ∧ (∀ e, a e = t) ∧ ∀ j, b j = t * distN (sess.src j) (sess.dst j) := by
  obtain ⟨hval, ⟨j0, hj0⟩, r, hr, heq⟩ := h
  have hα : 0 < (39 - c) / (57 / 14) := div_pos (by linarith) (by norm_num)
  have hβ : 0 < (c - 489 / 14) / (57 / 14) := div_pos (by linarith) (by norm_num)
  have hf : r = (189 + c) / 228 := by
    rw [hr.unique (flow_capacity (by linarith)),
      min_eq_right (a := (24 + c) / 60) (by rw [div_le_div_iff₀] <;> linarith),
      min_eq_left (by rw [div_le_one] <;> linarith)]
  have hR : Carries net sess
      (times ((39 - c) / (57 / 14)) (ofTable 112 lowTable) ++
        times ((c - 489 / 14) / (57 / 14)) (ofTable 176 topTable)) (capOZ c)
      (fun j => r * (1 : Fin 60 → ℝ) j) := by
    refine carries_low.comb carries_top hα.le hβ.le
      (withCap_comb (by field_simp; ring) (le_of_eq (by field_simp; ring))) (fun j => le_of_eq ?_)
    rw [hf]; simp only [Pi.one_apply]; field_simp; ring
  have hp := tight_paths hval hR.1 hR.2.1 hR.2.2 heq.le
  have hlow : ∀ y ∈ lowTable, len a y.2.1 = b y.1 :=
    table_paths (f := id) (D := 112) (by norm_num) hα
      (fun y hy => amounts_pos y (List.mem_append_left _ hy)) (fun y hy =>
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hy))) hp
  have htop : ∀ y ∈ topTable, len a y.2.1 = b y.1 :=
    table_paths (f := id) (D := 176) (by norm_num) hβ
      (fun y hy => amounts_pos y (List.mem_append_right _ hy)) (fun y hy =>
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hy))) hp
  obtain ⟨h3, h4⟩ := conclude fun y hy => (List.mem_append.mp hy).elim (hlow y) (htop y)
  refine ⟨a oz, lt_of_le_of_ne (hval.1 oz) ?_, h3, h4⟩
  intro h0
  exact hj0 (by rw [h4, ← h0, zero_mul])

/-- Every protocol that uses fewer transmissions than the sum of its distances beats routing on the
whole interval, when it is combined with paths. -/
theorem short_protocol {u : Fin 52 → ℕ} {v : Fin 60 → ℕ}
    (hs : ∑ e, u e < ∑ j, distN (sess.src j) (sess.dst j) * v j) {c : ℝ}
    (h1 : 489 / 14 < c) (h2 : c < 39) : Beats net sess u v (capOZ c) 1 := by
  refine beats_of_improves net_basic.2.2.2.2.2.1 (fun e => ?_) (fun _ => zero_lt_one)
    (fun a b h => ?_)
  · unfold capOZ withCap
    split_ifs
    · linarith
    · exact_mod_cast net_basic.2.2.1 e
  · obtain ⟨t, ht, ha, hb⟩ := only_distance h1 h2 h
    unfold Improves
    simp only [ha, hb, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) ht

/-- For `0 < θ < 634 / 681`, every tight inequality is a multiple of the distance bound. -/
theorem only_distance' {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 634 / 681) {a : Fin 52 → ℝ}
    {b : Fin 60 ⊕ Fin 12 → ℝ}
    (h : IsTight net exchange (fun e => cap e) (demand θ) a b) :
    ∃ t, 0 < t ∧ (∀ e, a e = t) ∧ ∀ j, b j = t * distN (exchange.src j) (exchange.dst j) := by
  obtain ⟨hval, ⟨j0, hj0⟩, r, hr, heq⟩ := h
  have hf : r = 227 / 228 := by
    rw [hr.unique (flow_traffic h1.le (by linarith)),
      min_eq_left (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)]
  -- the routing at `θ = 0` for the capacity 38
  have hR0 : Carries net sess (times (14 / 57) (ofTable 112 lowTable) ++
      times (43 / 57) (ofTable 176 topTable)) (fun e => cap e)
      (fun j => 227 / 228 * (1 : Fin 60 → ℝ) j) := by
    rw [← capOZ_38]
    exact carries_low.comb carries_top (by norm_num) (by norm_num)
      (withCap_comb (by norm_num) (by norm_num))
      (fun j => le_of_eq (by simp only [Pi.one_apply]; norm_num))
  have hα : 0 < 1 - θ * 681 / 634 := by linarith
  have hβ : 0 < θ * 681 / 634 := by positivity
  have hR : Carries net exchange
      (times (1 - θ * 681 / 634) (lift (times (14 / 57) (ofTable 112 lowTable) ++
        times (43 / 57) (ofTable 176 topTable))) ++
        times (θ * 681 / 634) (ofTable 1368 starTable)) (fun e => cap e)
      (fun j => r * demand θ j) := by
    refine (carries_lift hR0).comb carries_star hα.le hβ.le
      (fun e => le_of_eq (by ring)) (fun j => le_of_eq ?_)
    rw [hf]
    rcases j with j | j
    · simp only [demand, Sum.elim_inl]; split_ifs <;> ring
    · simp only [demand, Sum.elim_inr]; ring
  have hp := tight_paths hval hR.1 hR.2.1 hR.2.2 heq.le
  have hlow : ∀ y ∈ lowTable, len a y.2.1 = b (.inl y.1) :=
    table_paths (f := Sum.inl) (D := 112) (by norm_num) (mul_pos hα (by norm_num : (0:ℝ) < 14 / 57))
      (fun y hy => amounts_pos y (List.mem_append_left _ hy)) (fun y hy => by
        refine List.mem_append_left _ ?_
        rw [mul_assoc]
        exact List.mem_map_of_mem (f := fun x : Part (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12) =>
          (⟨x.sess, x.path, (1 - θ * 681 / 634) * x.amount⟩ : Part _ _ _))
          (List.mem_map_of_mem (f := fun x : Part (Fin 29) (Fin 52) (Fin 60) =>
            (⟨.inl x.sess, x.path, x.amount⟩ : Part (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12)))
          (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hy))))) hp
  have htop : ∀ y ∈ topTable, len a y.2.1 = b (.inl y.1) :=
    table_paths (f := Sum.inl) (D := 176) (by norm_num) (mul_pos hα (by norm_num : (0:ℝ) < 43 / 57))
      (fun y hy => amounts_pos y (List.mem_append_right _ hy)) (fun y hy => by
        refine List.mem_append_left _ ?_
        rw [mul_assoc]
        exact List.mem_map_of_mem (f := fun x : Part (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12) =>
          (⟨x.sess, x.path, (1 - θ * 681 / 634) * x.amount⟩ : Part _ _ _))
          (List.mem_map_of_mem (f := fun x : Part (Fin 29) (Fin 52) (Fin 60) =>
            (⟨.inl x.sess, x.path, x.amount⟩ : Part (Fin 29) (Fin 52) (Fin 60 ⊕ Fin 12)))
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hy))))) hp
  obtain ⟨h3, h4⟩ := conclude (b := fun j => b (.inl j))
    fun y hy => (List.mem_append.mp hy).elim (hlow y) (htop y)
  have h5 : ∀ j, b j = a oz * distN (exchange.src j) (exchange.dst j) := by
    rintro (j | j)
    · exact h4 j
    · have : ∀ j : Fin 12, ∃ y ∈ starTable, y.1 = .inr j ∧ 0 < y.2.2 ∧
          y.2.1.length = distN (exchange.src (.inr j)) (exchange.dst (.inr j)) := by decide +kernel
      obtain ⟨y, hy, h6, h7, h8⟩ := this j
      have h9 := hp ⟨y.1, y.2.1, θ * 681 / 634 * (y.2.2 / (1368 : ℕ))⟩
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hy)))
      have h10 : (0 : ℝ) < y.2.2 := by exact_mod_cast h7
      have h11 := (mul_eq_zero.mp h9).resolve_right
        (mul_pos hβ (div_pos h10 (by norm_num))).ne'
      have h12 : a = fun _ => a oz := funext h3
      simp only at h11
      rw [h12, len_const, h6, h8] at h11
      linarith
  refine ⟨a oz, lt_of_le_of_ne (hval.1 oz) ?_, h3, h5⟩
  intro h0
  exact hj0 (by rw [h5, ← h0, zero_mul])

end PlanarGap

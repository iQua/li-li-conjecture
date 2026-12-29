import PlanarGap.Critical

/-!
# How tight inequalities change when traffic moves

For 0 < θ < 1 all 72 demands are positive. Before 634/681 only the distance inequality is
tight up to scaling. At the breakpoint both fan cuts join it. Above the breakpoint only
the two cuts generate the tight inequalities. The coefficients are unique.
-/

namespace PlanarGap.Critical
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

def budget (a : E → ℝ) : ℝ := ∑ e, a e * (cap e:ℝ)
def volume (b : J → ℝ) (t : ℝ) : ℝ := ∑ j, b j * demand t j
def gap (a : E → ℝ) (b : J → ℝ) (t : ℝ) : ℝ :=
  (28 + 12*t) * budget a - 39 * volume b t

lemma vol_factor (b : J → ℝ) (t r : ℝ) :
    ∑ j, b j * (r * demand t j) = r * volume b t := by
  rw [volume, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma gap_affine (a : E → ℝ) (b : J → ℝ) (t : ℝ) :
    (1-t) * gap a b (634/681) + (t-634/681) * gap a b 1 =
      (1-634/681) * gap a b t := by
  have hv : (1-t)*volume b (634/681) + (t-634/681)*volume b 1 =
      (1-634/681)*volume b t := by
    simp only [volume, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    rintro (j|j) _
    · simp only [demand, Sum.elim_inl]; split_ifs <;> ring
    · simp only [demand, Sum.elim_inr]; ring
  unfold gap
  linear_combination -39 * hv

lemma high_rate {t : ℝ} (hl : 634/681 ≤ t) (hu : t ≤ 1) :
    IsGreatest {r | RouteRate net exchange (fun e => cap e) (demand t) r}
      (39 / (28+12*t)) := by
  have h := flow_traffic (by linarith : 0 ≤ t) hu
  rw [min_eq_right (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)] at h
  exact h

lemma gap_nonneg {a : E → ℝ} {b : J → ℝ} (hv : IsValid net exchange a b)
    {t : ℝ} (hl : 634/681 ≤ t) (hu : t ≤ 1) : 0 ≤ gap a b t := by
  have ht : 0 ≤ t := by linarith
  have H : RouteRate net exchange (fun e => cap e) (demand t) (39/(28+12*t)) :=
    (high_rate hl hu).1
  have hh := hv.2.2 _ _ (fun _ => Nat.cast_nonneg _) (fun j =>
    mul_nonneg (by positivity) (demand_nonneg ht hu j)) H
  rw [vol_factor,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 28+12*t)] at hh
  change 39 * volume b t ≤ budget a * (28+12*t) at hh
  unfold gap
  linarith

lemma high_tight_iff {a : E → ℝ} {b : J → ℝ} {t : ℝ} (hl : 634/681 ≤ t) (hu : t ≤ 1) :
    IsTight net exchange (fun e => cap e) (demand t) a b ↔
      IsValid net exchange a b ∧ (∃ j, b j ≠ 0) ∧ gap a b t = 0 := by
  have H := high_rate hl hu
  have D : 0 < 28+12*t := by linarith
  have eqv : budget a = ∑ j, b j * ((39/(28+12*t))*demand t j) ↔ gap a b t = 0 := by
    rw [vol_factor,div_mul_eq_mul_div,eq_div_iff D.ne',gap,sub_eq_zero,mul_comm (budget a)]
  constructor
  · rintro ⟨hv,hb,r,hr,he⟩
    rw [hr.unique H] at he
    exact ⟨hv,hb,eqv.mp he⟩
  · rintro ⟨hv,hb,hg⟩
    exact ⟨hv,hb,_,H,eqv.mpr hg⟩

/-- Any tight inequality strictly beyond the transition remains tight at it. -/
lemma high_to_star {a : E → ℝ} {b : J → ℝ} {t : ℝ} (hl : 634/681 ≤ t) (hu : t < 1)
    (h : IsTight net exchange (fun e => cap e) (demand t) a b) :
    IsTight net exchange (fun e => cap e) (demand (634/681)) a b := by
  obtain ⟨hv,hb,hg⟩ := (high_tight_iff hl hu.le).mp h
  apply (high_tight_iff le_rfl (by norm_num)).mpr
  refine ⟨hv,hb,?_⟩
  have hx := gap_affine a b t
  rw [hg, mul_zero] at hx
  have h1 := mul_nonneg (sub_nonneg.mpr hl) (gap_nonneg hv (by norm_num) le_rfl)
  have h2 := gap_nonneg hv le_rfl (by norm_num)
  by_contra hn
  have h3 := mul_pos (sub_pos.mpr hu) (lt_of_le_of_ne h2 (Ne.symm hn))
  linarith

def cutE (s : V → Bool) (e : E) := cross s (net.ends e)
def cutJ (s : V → Bool) (j : J) := cross s (exchange.src j,exchange.dst j)
def km (j : J) := distN (exchange.src j) (exchange.dst j)
def cost (x y z : ℝ) (e : E) := x + (cutE c1 e:ℝ)*y + (cutE c2 e:ℝ)*z
def payoff (x y z : ℝ) (j : J) := (km j:ℝ)*x + (cutJ c1 j:ℝ)*y + (cutJ c2 j:ℝ)*z

lemma budget_cost (x y z : ℝ) : budget (cost x y z) = 227*x+39*(y+z) := by
  have h0 : ∑ e, cap e = 227 := by decide +kernel
  have h1 : ∑ e, cutE c1 e * cap e = 39 := by decide +kernel
  have h2 : ∑ e, cutE c2 e * cap e = 39 := by decide +kernel
  calc _ = (↑(∑ e, cap e):ℝ)*x + (↑(∑ e, cutE c1 e * cap e):ℝ)*y +
           (↑(∑ e, cutE c2 e * cap e):ℝ)*z := by
          unfold budget cost
          push_cast
          simp only [sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
       _ = _ := by rw [h0,h1,h2]; push_cast; ring

def count0 (d : J → ℕ) : ℕ := ∑ j, d j * (if j.isLeft then 1 else 0)
def slope (d : J → ℕ) : ℤ := ∑ j, (d j : ℤ) *
    (Sum.elim (fun j : Fin 60 => if j.1 < 12 then -1 else 0) (fun _ => 1) j)
lemma volume_payoff (x y z t : ℝ) :
    volume (payoff x y z) t = 228*x + (28+12*t)*(y+z) := by
  have hv (d : J → ℕ) : volume (fun j => d j) t = count0 d + t * slope d :=
    sum_demand t univ d
  have h0 : count0 km = 228 ∧ slope km = 0 := by decide +kernel
  have h1 : count0 (cutJ c1) = 28 ∧ slope (cutJ c1) = 12 := by decide +kernel
  have h2 : count0 (cutJ c2) = 28 ∧ slope (cutJ c2) = 12 := by decide +kernel
  calc _ = volume (fun j => km j) t*x + volume (fun j => cutJ c1 j) t*y +
           volume (fun j => cutJ c2 j) t*z := by
          simp only [volume, payoff, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
       _ = _ := by
          rw [hv,hv,hv,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]; push_cast; ring

lemma cut_le (s : V → Bool) (j : J) {p : List (E × V)}
    (h : net.IsPath (exchange.src j) p (exchange.dst j)) :
    (cutJ s j : ℝ) ≤ len (fun e => (cutE s e : ℝ)) p := by
  have haux : ∀ e, |(cross s (exchange.src j,(net.ends e).1):ℝ) -
          cross s (exchange.src j,(net.ends e).2)| ≤ (cutE s e:ℝ) := by
    intro e
    unfold cutE cross
    cases s (exchange.src j) <;> cases s (net.ends e).1 <;> cases s (net.ends e).2 <;> norm_num
  have H := potential_le (N := net) (l := fun e => (cutE s e:ℝ))
    (fun v => (cross s (exchange.src j,v):ℝ)) haux p _ _ h.1
  have eq : cross s (exchange.src j,exchange.src j) = 0 := by simp [cross]
  simpa only [eq,Nat.cast_zero,sub_zero,cutJ] using H

lemma cost_valid {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IsValid net exchange (cost x y z) (payoff x y z) := by
  apply isValid_iff.mpr
  refine ⟨fun e => by unfold cost; positivity,fun j => by unfold payoff; positivity,?_⟩
  intro j p hp
  have eq : len (cost x y z) p =
      len (fun _ => 1) p*x + len (fun e => (cutE c1 e:ℝ)) p*y +
      len (fun e => (cutE c2 e:ℝ)) p*z := by
    simp only [len,cost,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (distN_le hp) hx)
    (mul_le_mul_of_nonneg_right (cut_le c1 j hp) hy))
    (mul_le_mul_of_nonneg_right (cut_le c2 j hp) hz)

lemma gap_cost (x y z t : ℝ) : gap (cost x y z) (payoff x y z) t =
    2724*(t-634/681)*x := by
  rw [gap,budget_cost,volume_payoff]; ring

lemma payoff_pos {x y z : ℝ} (hx : 0 ≤ x) (h : 0 < x+y+z) :
    ∃ j, payoff x y z j ≠ 0 := by
  refine ⟨.inr 0,?_⟩
  change ((3:ℕ):ℝ)*x + ((1:ℕ):ℝ)*y + ((1:ℕ):ℝ)*z ≠ 0
  norm_num; linarith

/-- The tight cone is generated by the distance inequality below the transition,
    both fan cuts above it, and all three at it. As in IsTight, zero is excluded.
    The transport cost and the payoff are both characterized. -/
theorem transition_iff {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (a : E → ℝ) (b : J → ℝ) :
    IsTight net exchange (fun e => cap e) (demand t) a b ↔
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z ∧
      (t < 634/681 → y = 0 ∧ z = 0) ∧ (634/681 < t → x = 0) ∧
      a = cost x y z ∧ b = payoff x y z := by
  constructor
  · intro h
    rcases lt_or_ge t (634/681) with hlow | hhigh
    · obtain ⟨x,hx,ha,hb⟩ := only_distance' h0 hlow h
      refine ⟨x,0,0,hx.le,le_rfl,le_rfl,by linarith,fun _ => ⟨rfl,rfl⟩,
        fun _ => by linarith,?_,?_⟩
      · funext e; simp only [cost,ha,mul_zero,add_zero]
      · funext j; simp only [payoff,hb,km,mul_zero,add_zero]; exact mul_comm _ _
    obtain ⟨x,y,z,hx,hy,hz,ha,hb⟩ := critical_face (high_to_star hhigh h1 h)
    have hA : a = cost x y z := funext ha
    have hB : b = payoff x y z := funext hb
    have tot : 0 < x+y+z := by
      by_contra! hn
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      have hz0 : z = 0 := by linarith
      obtain ⟨j,hj⟩ := h.2.1
      exact hj (by simp [hB,hx0,hy0,hz0,payoff])
    refine ⟨x,y,z,hx,hy,hz,tot,fun ht => False.elim (ht.not_ge hhigh),?_,hA,hB⟩
    intro ht
    have hg := ((high_tight_iff hhigh h1.le).mp h).2.2
    rw [hA,hB,gap_cost] at hg
    exact (mul_eq_zero.mp hg).resolve_left (mul_pos (by norm_num) (sub_pos.mpr ht)).ne'
  · rintro ⟨x,y,z,hx,hy,hz,hs,hl,hh,rfl,rfl⟩
    have hv := cost_valid hx hy hz
    have hp := payoff_pos hx hs
    rcases lt_or_ge t (634/681) with hlow | hhigh
    · have hf := flow_traffic h0.le h1.le
      rw [min_eq_left (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)] at hf
      refine ⟨hv,hp,_,hf,?_⟩
      change budget (cost x y z) = _
      rw [vol_factor,budget_cost,volume_payoff,(hl hlow).1,(hl hlow).2]; ring
    · apply (high_tight_iff hhigh h1.le).mpr
      refine ⟨hv,hp,?_⟩
      rw [gap_cost]
      rcases hhigh.eq_or_lt with hte | ht
      · rw [← hte]; ring
      · rw [hh ht]; ring

/-- Uniqueness holds for the edge coefficients alone. -/
theorem unique_weights {x y z u v w : ℝ} (he : cost x y z = cost u v w) :
    x = u ∧ y = v ∧ z = w := by
  have h₀ := congrFun he 51
  have h₁ := congrFun he 14
  have h₂ := congrFun he 31
  have h : ∀ e ∈ ([51,14,31] : List E),
      cutE c1 e = (if e = 14 then 1 else 0) ∧
      cutE c2 e = (if e = 31 then 1 else 0) := by decide +kernel
  have k₀ := h 51 (by decide)
  have k₁ := h 14 (by decide)
  have k₂ := h 31 (by decide)
  norm_num [cost,k₀.1,k₀.2,k₁.1,k₁.2,k₂.1,k₂.2] at h₀ h₁ h₂
  exact ⟨h₀,by linarith,by linarith⟩

end
end PlanarGap.Critical

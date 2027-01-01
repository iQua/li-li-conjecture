import NineSites.Assembly
import NineSites.Noncut
import NineSites.Loss.Main
import NineSites.Loss.Held
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

/-!
# The success bound with the constant two

`SuccessBound C` is the statement with the constant `C`: every randomized protocol with at most nine
coding sites and joint success probability `p > 0` leaves `max (R - C * log₂ (1 / p)) 0` bits
fractionally routable for all pairs of sites at once, where `R` is the total size of the messages
between the two sites in both directions. The constant does not depend on the network, on the
capacities or on the number of messages.

* `success_bound_two`: the bound holds with the constant two. The hypotheses are the recorded runs:
  the list of tables is complete, and every table has a certificate whose charge the program
  `ninecharge` has compared with the length of the maximal pairs.
* `success_bound_two_pairs`: in particular the full size `max (R - 2 * log₂ (1 / p)) 0` is routable for
  all pairs at once, divided among the messages of each pair in proportion to their sizes.
* `two_le_of_successBound`: no smaller constant is possible. This has no hypothesis.
* `successBound_iff` puts both together.
-/
namespace NineSites
open Finset

/-! ### Completeness for a set of tables -/

namespace Topo
open Module NineSites.Cone NineSites.Met NineSites.Mom

/-- `extract` for any set that contains the tables. -/
theorem extract_mem {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (hrays : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])))
    (hall : ∀ v, Cone.Ray (En 9) univ v → zset univ v ∈ Orbits data {i | i < data.size})
    (hgood : ∀ i < data.size, ∃ find, pointOk tab n find (data.getD i #[]) = true)
    {L : Set Checker.Table} (hcert : ∀ k < n, tab k ∈ L) : Completeness L := by
  intro D hD hpos
  obtain ⟨t, ht, hle, heq⟩ := exists_size hD hpos
  have hw := ray_of_extreme hD hpos ht hle heq
  obtain ⟨i, hi, σ, π, hπ, e⟩ := hall _ hw
  obtain ⟨find, hok⟩ := hgood i hi
  set x := data.getD i #[] with hx
  -- the two representatives of the ray are proportional
  have hm' := (matOf_mat 9 x).pull σ π
  obtain ⟨c, hc⟩ := hw.ray (slack (x.getD 0 0 : ℝ) (pull σ π (matOf 9 x))) (slack_mem hm')
    fun q _ h0 => mem_zero.1 (e ▸ mem_zero.2 h0)
  have h0 : slack ((x.getD 0 0 : ℝ) - c * t) (fun i j => pull σ π (matOf 9 x) i j - c * matD t D i j)
      = 0 := by
    funext q
    have := hc q (mem_univ _)
    simp only [slack, rho] at this ⊢
    show _ = (0 : ℝ)
    linear_combination this
  obtain ⟨h1, h2⟩ := slack_inj (by norm_num) ⟨fun i j => by rw [hm'.symm i j, (matD_mat hD t).symm i j],
    fun i => by rw [hm'.diag, (matD_mat hD t).diag]⟩ h0
  have h1 : (x.getD 0 0 : ℝ) = c * t := sub_eq_zero.1 h1
  have h2 : ∀ i j, pull σ π (matOf 9 x) i j = c * matD t D i j := fun i j => sub_eq_zero.1 (h2 i j)
  have hc0 : 0 < c := by
    have h3 := ((ray_iff (by norm_num) (matOf_mat 9 x)).1 (hrays i hi)).1
    rw [h1] at h3
    exact (pos_iff_pos_of_mul_pos h3).2 ht
  -- the signs at the sites of the listed point
  let ε := Equiv.ofBijective π hπ
  have hε : ∀ i, ε.symm (π i) = i := fun i => ε.symm_apply_apply i
  obtain ⟨a, ha, ha0, hat⟩ := exists_cutPoint fun i => σ (ε.symm i)
  have hT : ∀ i j, ((twice x a (place (π i) (π j)) : ℤ) : ℝ) = 2 * c * D i j := by
    intro i j
    have h3 := h2 i j
    unfold twice
    push_cast
    rw [← place_eq, ← place_eq, hat, hε, hε, h1]
    unfold pull matD at h3
    linear_combination -h3
  have hok := List.all_eq_true.1 hok a ha
  unfold switchOk at hok
  rw [Bool.or_eq_true, Bool.or_eq_true] at hok
  rcases hok with (hok | hok) | hok
  · -- a zero entry
    exfalso
    obtain ⟨p, hp, h3⟩ := List.any_eq_true.1 hok
    obtain ⟨i', j', hne, h4⟩ := place_cover ⟨p, List.mem_range.1 hp⟩
    obtain ⟨i', rfl⟩ := hπ.2 i'
    obtain ⟨j', rfl⟩ := hπ.2 j'
    have h5 := hT i' j'
    rw [h4, beq_iff_eq.1 h3] at h5
    have h6 := hpos i' j' fun h => hne (by rw [h])
    have h7 := mul_pos (mul_pos two_pos hc0) h6
    rw [← h5] at h7
    simp at h7
  · -- the common rows
    exfalso
    rw [Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨h192, hfew⟩ := hok
    obtain ⟨P, ws, h⟩ := exists_tight x (by rwa [rows_length] at h192)
    have hP : (tr x a).toSet ⊆ P := by rw [h.trace]; exact posOf_sub _
    have h3 : 3 ≤ Cone.dim (face (En 9) ((tr x a).toSet.image ws)) univ := by
      unfold fewCommon at hfew
      rw [Bool.or_eq_true, decide_eq_true_iff] at hfew
      rcases hfew with h4 | h4
      · have h5 := h.dim_count hP
        change (tr x a).count < 35 at h4
        omega
      · have h5 := h.dim_ge hP (by norm_num) h4
        omega
    obtain ⟨γ, hγ, hγ'⟩ := relabel σ hπ
    have h4 : zset univ (slack t (matD t D)) ∩ zset univ (slack 1 oneM) =
        img γ (zset univ (vecOf 9 x) ∩ zset univ (vecOf 9 a)) := by
      rw [img_inter, ← zset_univ_tw, ← zset_univ_tw, e]
      unfold vecOf
      rw [hγ' _ _ (matOf_mat 9 x), hγ' _ _ (matOf_mat 9 a)]
      have h5 : pull σ π (matOf 9 a) = oneM := by
        funext i j
        unfold pull oneM
        rw [hat, hε, hε]
        have h6 := Mom.sg_mul_self (σ i)
        have h7 := Mom.sg_mul_self (σ j)
        linear_combination (Mom.sg (σ j) * Mom.sg (σ j)) * h6 + h7
      rw [h5, ha0]; norm_num
    have h5 := dim_common hD hpos t
    rw [h4, dim_face_tw hγ, ← h.image_pos, ← h.trace] at h5
    omega
  · split at hok
    swap
    · simp at hok
    rename_i w _
    rw [Bool.and_eq_true, decide_eq_true_iff] at hok
    obtain ⟨hk, hw'⟩ := hok
    simp only [copyOk, Bool.and_eq_true, decide_eq_true_iff, Checker.all9_iff, beq_iff_eq] at hw'
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hw'
    refine ⟨tab w.k, hcert _ hk, Equiv.ofBijective _ ((Signed.bij h3).comp hπ),
      (w.v : ℝ) / (w.u * (2 * c)), by positivity, fun i j => ?_⟩
    have h7 := h6 (π i) (π j)
    have h8 : (w.u : ℝ) * (2 * c * D i j) =
        w.v * Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j)) := by
      have h9 : Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j)) =
        (((tab w.k).getD (9 * w.s.at (π i) + w.s.at (π j)) 0 : ℕ) : ℝ) := rfl
      rw [← hT, h9]; exact_mod_cast h7
    have h9 : (w.u : ℝ) ≠ 0 := by positivity
    have h10 : (2 * c : ℝ) ≠ 0 := by positivity
    show D i j = _ / _ * Checker.dist (tab w.k) (w.s.map h3 (π i)) (w.s.map h3 (π j))
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h9 h10), ← h8]; ring

end Topo

/-- The list is complete for any set that contains the tables. -/
theorem completeness_of_runs {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) {L : Set Checker.Table} (hL : ∀ k < n, tab k ∈ L) : Completeness L :=
  Topo.extract_mem (h.rays Met.conn_cuts).1 (h.rays Met.conn_cuts).2 h.points hL

/-! ### From prices to routing -/

theorem Scheme.success_le_one {V I τ : Type} [Fintype I] [LinearOrder τ] (P : Scheme V I τ) :
    P.success ≤ 1 := by
  classical
  unfold Scheme.success
  rw [← P.prob_sum]
  refine sum_le_sum fun s _ => mul_le_of_le_one_right (P.prob_nonneg s) ?_
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

section Bound
variable {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I]

open Classical in
/-- Sum over ordered pairs of sites: a message counts for both orders of its ends. -/
theorem sum_pairs {d : V → V → ℝ} (hd : Semimetric d) (src dst : I → V) (a : I → ℝ) :
    ∑ u, ∑ v, d u v * ∑ i with s(src i, dst i) = s(u, v), a i =
      2 * ∑ i, d (src i) (dst i) * a i := by
  have h1 : ∀ i, ∑ u, ∑ v, (if s(src i, dst i) = s(u, v) then d u v else 0) =
      2 * d (src i) (dst i) := by
    intro i
    by_cases h : src i = dst i
    · rw [h, hd.self, mul_zero]
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      split_ifs with h2
      · rcases Sym2.eq_iff.1 h2 with h3 | h3 <;> rw [← h3.1, ← h3.2, hd.self]
      · rfl
    · have h2 : ∀ u v, (if s(src i, dst i) = s(u, v) then d u v else 0) =
          (if src i = u then if dst i = v then d u v else 0 else 0) +
            if dst i = u then if src i = v then d u v else 0 else 0 := by
        intro u v
        by_cases h3 : src i = u
        · subst h3
          have h4 : ¬ dst i = src i := fun h5 => h h5.symm
          by_cases h5 : dst i = v
          · subst h5; simp [h4]
          · rw [if_neg]
            · simp [h4, h5]
            · rw [Sym2.eq_iff]; rintro (h6 | h6)
              exacts [h5 h6.2, h4 h6.2]
        · by_cases h4 : dst i = u
          · subst h4
            by_cases h5 : src i = v
            · subst h5
              rw [if_pos (Sym2.eq_swap)]; simp [h3]
            · rw [if_neg]
              · simp [h3, h5]
              · rw [Sym2.eq_iff]; rintro (h6 | h6)
                exacts [h3 h6.1, h5 h6.1]
          · rw [if_neg]
            · simp [h3, h4]
            · rw [Sym2.eq_iff]; rintro (h6 | h6)
              exacts [h3 h6.1, h4 h6.2]
      simp only [h2, sum_add_distrib]
      simp only [Finset.sum_ite_eq, mem_univ, if_true, Finset.sum_ite_irrel, sum_const_zero]
      rw [hd.symm (dst i)]; ring
  calc _ = ∑ u, ∑ v, ∑ i, (if s(src i, dst i) = s(u, v) then d u v else 0) * a i := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i, (∑ u, ∑ v, if s(src i, dst i) = s(u, v) then d u v else 0) * a i := by
        rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
        exact sum_congr rfl fun i _ => by simp only [sum_mul]
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [h1]; ring

open Classical in
/-- The inequalities behind the bound, in nats. -/
theorem Scheme.priced_two [Fintype τ] [LinearOrder τ] (hcomplete : Completeness Checker.Charged)
    (hV : Fintype.card V ≤ 9) (P : Scheme V I τ) (hP : 0 < P.success) (G : SimpleGraph U)
    (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) (a : I → ℝ)
    (ha : ∀ p : Sym2 V, ¬ p.IsDiag → ∑ i with s(P.src i, P.dst i) = p, a i ≤
      max (∑ i with s(P.src i, P.dst i) = p, P.rate i - 2 * Real.log (1 / P.success)) 0) :
    Priced G ι P.src P.dst a cap := by
  intro w hw d hd hdq
  obtain ⟨s, hne, hl⟩ := P.exists_seed hP
  set l := Real.log (1 / P.success)
  let R : V → V → ℝ := fun u v => ∑ i with s(P.src i, P.dst i) = s(u, v), P.rate i
  let M : V → V → Prop := fun u v => 2 * l < R u v
  have hM : ∀ u v, M u v → M v u := fun u v h => by
    simp only [M, R] at h ⊢
    rwa [Sym2.eq_swap]
  have key := price_held hcomplete hV (P.run s hne) M hM hd
  have hcount : ∀ {x y : U} (p : G.Walk x y),
      (p.edges.map w).sum = ∑ e, w e * (p.edges.count e : ℝ) := by
    intro x y p
    rw [sum_list_map_count]
    rw [← sum_subset (subset_univ p.edges.toFinset)]
    · exact sum_congr rfl fun e _ => by rw [nsmul_eq_mul, mul_comm]
    · intro e _ he
      rw [List.count_eq_zero_of_not_mem (by simpa using he)]
      simp
  have hload : ∑ t, d (P.tail t) (P.head t) * P.cost t ≤ ∑ e, w e * cap e := by
    calc _ ≤ ∑ t, ((walk t).edges.map w).sum * P.cost t :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hdq _ _ (walk t))
            (Real.log_natCast_nonneg _)
      _ = ∑ e, w e * ∑ t, ((walk t).edges.count e : ℝ) * P.cost t := by
          simp only [mul_sum, hcount, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun e _ => sum_congr rfl fun t _ => by ring
      _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hw e)
  -- the demands, pair by pair
  have h1 : 2 * ∑ i, d (P.src i) (P.dst i) * a i ≤
      ∑ u, ∑ v, (if M u v then d u v * R u v else 0) -
        2 * l * ∑ u, ∑ v, if M u v then d u v else 0 := by
    rw [← sum_pairs hd, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp [hd.self]
    have h2 := mul_le_mul_of_nonneg_left (ha s(u, v) (by simpa using huv)) (hd.nonneg u v)
    refine h2.trans (le_of_eq ?_)
    by_cases h : M u v
    · rw [if_pos h, if_pos h, max_eq_left (sub_nonneg.2 (le_of_lt h))]; ring
    · rw [if_neg h, if_neg h, max_eq_right (sub_nonpos.2 (not_lt.1 h))]; ring
  have h2 : ∑ u, ∑ v, (if M u v then d u v * R u v else 0) =
      2 * ∑ i, if M (P.src i) (P.dst i) then d (P.src i) (P.dst i) * P.rate i else 0 := by
    have h3 := sum_pairs (d := d) hd P.src P.dst
      (fun i => if M (P.src i) (P.dst i) then P.rate i else 0)
    have h4 : ∀ i, d (P.src i) (P.dst i) * (if M (P.src i) (P.dst i) then P.rate i else 0) =
        if M (P.src i) (P.dst i) then d (P.src i) (P.dst i) * P.rate i else 0 := fun i => by
      split_ifs <;> simp
    simp only [h4] at h3
    rw [← h3]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h5 : ∀ i ∈ univ.filter fun i => s(P.src i, P.dst i) = s(u, v),
        (if M (P.src i) (P.dst i) then P.rate i else 0) = if M u v then P.rate i else 0 := by
      intro i hi
      have h6 := (mem_filter.1 hi).2
      have h7 : M (P.src i) (P.dst i) ↔ M u v := by simp only [M, R, h6]
      simp only [h7]
    rw [sum_congr rfl h5]
    split_ifs
    · rfl
    · simp
  have h3 : 0 ≤ ∑ u, ∑ v, if M u v then d u v else 0 :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs; exacts [hd.nonneg u v, le_rfl]
  have h4 := mul_le_mul_of_nonneg_right hl h3
  change ∑ i, (if M (P.src i) (P.dst i) then d (P.src i) (P.dst i) * P.rate i else 0) ≤
    ∑ t, d (P.tail t) (P.head t) * P.cost t + _ at key
  rw [h2] at h1
  linarith

end Bound

/-! ### The statement -/

open Classical in
/-- **The success bound with the constant `C`.** Consider any network `G` with capacities `cap`, at
most nine coding sites `V` placed at its vertices, and any randomized protocol `P` whose
transmissions are sent along walks of `G` within the capacities. Sizes and capacities are in bits.
Let `a` be demands, one for each message, such that for every pair of different sites the total of
the demands between them, in both directions, is at most `max (R - C * log₂ (1 / p)) 0`, where `R` is
the total size of the messages between the two sites and `p > 0` the probability that all messages
are recovered. Then the demands `a` are fractionally routable within the capacities. -/
def SuccessBound (C : ℝ) : Prop :=
  ∀ (U V I τ : Type) [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ],
    Fintype.card V ≤ 9 → ∀ P : Scheme V I τ, 0 < P.success →
    ∀ (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
      (cap : Sym2 U → ℝ),
      (∀ e, ∑ t, ((walk t).edges.count e : ℝ) * Real.logb 2 (Fintype.card (P.Sym t)) ≤ cap e) →
    ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ Real.logb 2 (Fintype.card (P.Msg i))) →
      (∀ p : Sym2 V, ¬ p.IsDiag → ∑ i with s(P.src i, P.dst i) = p, a i ≤
        max (∑ i with s(P.src i, P.dst i) = p, Real.logb 2 (Fintype.card (P.Msg i)) -
          C * Real.logb 2 (1 / P.success)) 0) →
      Routable G ι P.src P.dst a cap

/-- Demands and capacities can be measured in another unit. -/
theorem Routable.of_scale {U V I : Type} [Fintype U] [Fintype I] {G : SimpleGraph U} {ι : V → U}
    {src dst : I → V} {a : I → ℝ} {cap : Sym2 U → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Routable G ι src dst (fun i => a i * c) (fun e => cap e * c)) :
    Routable G ι src dst a cap := by
  obtain ⟨h1, B, hB, weight, route, h2, h3, h4⟩ := h
  refine ⟨fun i hi => (mul_eq_zero.1 (h1 i hi)).resolve_right hc.ne', B, hB, weight, route, h2, h3,
    fun e => ?_⟩
  have := h4 e
  simp only [← mul_assoc, ← sum_mul] at this
  exact le_of_mul_le_mul_right this hc

open Classical in
/-- **The bound holds with the constant two**, given the list of tables and their certificates. -/
theorem successBound_two_of (hcomplete : Completeness Checker.Charged) : SuccessBound 2 := by
  intro U V I τ _ _ _ _ _ hV P hP G ι walk cap hcap a ha0 _ ha
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog : ∀ x : ℝ, Real.logb 2 x * Real.log 2 = Real.log x := fun x => by
    unfold Real.logb; field_simp
  refine Routable.of_scale h2 (routable_of_priced G ι P.src P.dst _
    (fun i => mul_nonneg (ha0 i) h2.le) _ (P.priced_two hcomplete hV hP G ι walk _ (fun e => ?_) _
      fun p hp => ?_))
  · have := mul_le_mul_of_nonneg_right (hcap e) h2.le
    rw [sum_mul] at this
    refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
    rw [mul_assoc, hlog]; rfl
  · have := mul_le_mul_of_nonneg_right (ha p hp) h2.le
    rw [max_mul_of_nonneg _ _ h2.le, zero_mul, sub_mul, sum_mul, sum_mul, mul_assoc, hlog] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    exact sum_congr rfl fun i _ => hlog _

open Classical in
/-- **The success bound with the constant two.** `h` says that the programs have accepted the list
of points and the tables; `hc` says that `ninecharge` has accepted all tables. -/
theorem success_bound_two {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) (hc : ∀ k < n, tab k ∈ Checker.Charged) : SuccessBound 2 :=
  successBound_two_of (completeness_of_runs h hc)

open Classical in
/-- **The success bound with the constant two**, with the full sizes. There are demands `a`, one for
each message and at most as large as the message, whose total for every pair of different sites
equals `max (R - 2 * log₂ (1 / p)) 0`, and they are fractionally routable within the capacities. -/
theorem success_bound_two_pairs {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) (hc : ∀ k < n, tab k ∈ Checker.Charged)
    {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ]
    (hV : Fintype.card V ≤ 9) (P : Scheme V I τ) (hP : 0 < P.success)
    (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
    (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * Real.logb 2 (Fintype.card (P.Sym t)) ≤ cap e) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ Real.logb 2 (Fintype.card (P.Msg i))) ∧
      (∀ p : Sym2 V, ∑ i with s(P.src i, P.dst i) = p, a i =
        max (∑ i with s(P.src i, P.dst i) = p, Real.logb 2 (Fintype.card (P.Msg i)) -
          2 * Real.logb 2 (1 / P.success)) 0) ∧
      Routable G ι P.src P.dst a cap := by
  set r : I → ℝ := fun i => Real.logb 2 (Fintype.card (P.Msg i)) with hr
  set l := Real.logb 2 (1 / P.success) with hl
  have hr0 : ∀ i, 0 ≤ r i := fun i =>
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  have hl0 : 0 ≤ l := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hP, one_mul]
    exact P.success_le_one
  let R : Sym2 V → ℝ := fun p => ∑ i with s(P.src i, P.dst i) = p, r i
  have hR0 : ∀ p, 0 ≤ R p := fun p => sum_nonneg fun i _ => hr0 i
  let θ : Sym2 V → ℝ := fun p => max (R p - 2 * l) 0 / R p
  have hθ0 : ∀ p, 0 ≤ θ p := fun p => div_nonneg (le_max_right _ _) (hR0 p)
  have hθ1 : ∀ p, θ p ≤ 1 := fun p =>
    div_le_one_of_le₀ (max_le (by linarith) (hR0 p)) (hR0 p)
  let a : I → ℝ := fun i => r i * θ s(P.src i, P.dst i)
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hr0 i) (hθ0 _)
  have ha1 : ∀ i, a i ≤ r i := fun i => mul_le_of_le_one_right (hr0 i) (hθ1 _)
  have ha : ∀ p : Sym2 V, ∑ i with s(P.src i, P.dst i) = p, a i = max (R p - 2 * l) 0 := by
    intro p
    have e : ∑ i with s(P.src i, P.dst i) = p, a i = R p * θ p := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp only [a, (mem_filter.1 hi).2]
    rw [e]
    rcases (hR0 p).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_sub, max_eq_right (by linarith)]
    · exact mul_div_cancel₀ _ h0.ne'
  exact ⟨a, fun i => ⟨ha0 i, ha1 i⟩, ha, success_bound_two h hc U V I τ hV P hP G ι walk cap hcap a
    ha0 ha1 fun p _ => (ha p).le⟩

/-! ### The constant cannot be lowered -/

/-- Two sites without a link. Each has a message of `r` bits for the other one, and each guesses that
the message meant for it is its own. -/
def guessOwn (r : ℕ) : Scheme (Fin 2) (Fin 2) Empty where
  src i := i
  dst i := 1 - i
  Msg _ := Fin (2 ^ r)
  tail := Empty.elim
  head := Empty.elim
  Sym := Empty.elim
  symFintype := fun t => t.elim
  Seed := Unit
  prob _ := 1
  prob_nonneg _ := zero_le_one
  prob_sum := by simp
  enc _ t := t.elim
  causal _ t := t.elim
  guess _ i ω := ω (1 - i)
  view _ i ω ν hm _ := hm (1 - i) rfl

/-- All messages are recovered when the two messages are equal. -/
theorem guessOwn_success (r : ℕ) : (guessOwn r).success = (1 / 2) ^ r := by
  classical
  have hcard : ((guessOwn r).good ()).card = 2 ^ r := by
    rw [← Fintype.card_fin (2 ^ r), ← card_univ]
    refine card_bij' (fun ω _ => (ω 0 : Fin (2 ^ r))) (fun m _ => fun _ => m) (fun _ _ => mem_univ _)
      (fun m _ => (Scheme.mem_good _).2 fun i => rfl) (fun ω hω => ?_) (fun m _ => rfl)
    funext i
    have := (Scheme.mem_good _).1 hω
    have h1 : ω 1 = ω 0 := this 0
    fin_cases i
    · rfl
    · exact h1.symm
  have hall : Fintype.card (∀ i, (guessOwn r).Msg i) = 2 ^ r * 2 ^ r := by
    have : Fintype.card (Fin 2 → Fin (2 ^ r)) = 2 ^ r * 2 ^ r := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sq]
    convert this
  unfold Scheme.success
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  have h1 : (1 : ℝ) * (((2 ^ r : ℕ) : ℝ) / ((2 ^ r * 2 ^ r : ℕ) : ℝ)) = (1 / 2) ^ r := by
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    rw [one_div, inv_pow]
    push_cast
    field_simp
  refine Eq.trans (congrArg₂ (fun x y : ℕ => (1 : ℝ) * ((x : ℝ) / (y : ℝ))) hcard ?_) h1
  convert hall

/-- Each of the two messages has `r` bits. -/
theorem guessOwn_size (r : ℕ) (i : Fin 2) :
    Real.logb 2 (Fintype.card ((guessOwn r).Msg i)) = r := by
  have : Fintype.card ((guessOwn r).Msg i) = 2 ^ r := Fintype.card_fin _
  rw [this]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- The logarithm of the inverse success probability is `r` bits. -/
theorem guessOwn_loss (r : ℕ) : Real.logb 2 (1 / (guessOwn r).success) = r := by
  rw [guessOwn_success, one_div_pow, one_div_one_div, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

/-- Nothing can be routed between two sites without a link. -/
theorem guessOwn_routable {r : ℕ} {a : Fin 2 → ℝ} {cap : Sym2 (Fin 2) → ℝ}
    (h : Routable (⊥ : SimpleGraph (Fin 2)) id (guessOwn r).src (guessOwn r).dst a cap) :
    ∀ i, a i = 0 := by
  refine fun i => h.1 i ?_
  change ¬ (⊥ : SimpleGraph (Fin 2)).Reachable i (1 - i)
  rw [SimpleGraph.reachable_bot]
  revert i
  decide

/-- **The constant two is optimal.** The success bound with the constant `C` fails for every `C < 2`,
already for two sites without a link. -/
theorem two_le_of_successBound {C : ℝ} (h : SuccessBound C) : 2 ≤ C := by
  classical
  by_contra hn
  push Not at hn
  let P := guessOwn 1
  have hsize : ∀ i, Real.logb 2 (Fintype.card (P.Msg i)) = 1 := fun i => by
    rw [guessOwn_size, Nat.cast_one]
  have hl : Real.logb 2 (1 / P.success) = 1 := by rw [guessOwn_loss, Nat.cast_one]
  let c : ℝ := min 1 ((2 - C) / 2)
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hpair : ∀ p : Sym2 (Fin 2), ¬ p.IsDiag → ∀ i, s(P.src i, P.dst i) = p := by
    change ∀ p : Sym2 (Fin 2), ¬ p.IsDiag → ∀ i : Fin 2, s(i, 1 - i) = p
    decide
  have h1 := h (Fin 2) (Fin 2) (Fin 2) Empty (by simp) P (by rw [guessOwn_success]; positivity) ⊥ id
    (fun t => t.elim) (fun _ => 0) (fun e => by simp) (fun _ => c) (fun _ => hc.le)
    (fun i => by rw [hsize]; exact min_le_left _ _) (fun p hp => ?_)
  · exact hc.ne' (guessOwn_routable h1 0)
  · refine le_max_of_le_left ?_
    rw [sum_filter, sum_filter, hl]
    simp only [if_pos (hpair p hp _), hsize, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
    have := min_le_right 1 ((2 - C) / 2)
    change 2 * c ≤ 2 - C
    linarith

open Classical in
/-- **The strongest constant.** The success bound holds exactly for the constants `C ≥ 2`. -/
theorem successBound_iff {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) (hc : ∀ k < n, tab k ∈ Checker.Charged) (C : ℝ) :
    SuccessBound C ↔ 2 ≤ C := by
  refine ⟨two_le_of_successBound, fun hC => ?_⟩
  intro U V I τ _ _ _ _ _ hV P hP G ι walk cap hcap a ha0 ha1 ha
  refine success_bound_two h hc U V I τ hV P hP G ι walk cap hcap a ha0 ha1 fun p hp => ?_
  refine (ha p hp).trans (max_le_max ?_ le_rfl)
  have h1 : 0 ≤ Real.logb 2 (1 / P.success) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hP, one_mul]
    exact P.success_le_one
  linarith [mul_le_mul_of_nonneg_right hC h1]

end NineSites

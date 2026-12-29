import PlanarGap.Optimal
import PlanarGap.Merged
import PlanarGap.Transition
import PlanarGap.FanFlow
import PlanarGap.FanPlanar
import PlanarGap.FanThree

/-!
# The theorems of the paper

All definitions that the statements use are in `Model.lean` (networks, routing, codes),
`Rounds.lean` (rounds), `Linear.lean` (linear codes), `Planar.lean` (plane drawings), `Tight.lean`
(tight inequalities), `Optimal.lean` (optimal lengths) and `Network.lean`, `Traffic.lean`, `Merged.lean`, `Fans.lean` (the networks).
-/

open Finset

namespace PlanarGap

/-- **Lemma 1.** Every session has a shortest path through `O`. The distances are three for `x_A`,
`x_B`, `v_L`, `v_R` and four for all other sessions, their sum is 228, and the total capacity is
`189 + c`. (`kind` numbers the vertices `U, V, Y, A, B, C, D, L, R` of a fan from 0.) -/
theorem lemma1 :
    (∀ j, IsLeast {n | ∃ p, net.IsPath (sess.src j) p (sess.dst j) ∧ p.length = n}
      (distN (sess.src j) (sess.dst j))) ∧
    (∀ j, distN (sess.src j) 0 + distN 0 (sess.dst j) = distN (sess.src j) (sess.dst j)) ∧
    (∀ j, distN (sess.src j) (sess.dst j) =
      if (kind (sess.src j), kind (sess.dst j)) ∈ [(3, 2), (4, 0), (7, 1), (8, 1)] then 3 else 4) ∧
    ∑ j, distN (sess.src j) (sess.dst j) = 228 ∧ ∀ c, ∑ e, capOZ c e = 189 + c := by
  refine ⟨fun j => ⟨?_, ?_⟩, by decide +kernel, by decide +kernel, sum_dist, fun c => ?_⟩
  · obtain ⟨y, hy, rfl, h2⟩ := low_shortest j
    have : ∀ y ∈ lowTable, net.IsPath (sess.src y.1) y.2.1 (sess.dst y.1) := by decide +kernel
    exact ⟨y.2.1, this y hy, h2⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := distN_le hp
    rw [len_const, one_mul] at this
    exact_mod_cast this
  · have := sum_withCap cap oz (fun _ => True) trivial c
    have h2 : (∑ e with True ∧ e ≠ oz, cap e) = 189 := by decide +kernel
    rw [h2] at this
    simpa using this

/-- **Theorem 1.** The network is planar. Its best routing rate is `227 / 228`, and its coding
capacity is one, for arbitrary functions and alphabets. Over every field, a linear code delivers `n`
symbols per session in `n + 3` rounds. -/
theorem theorem1 :
    (∃ pos : Fin 29 → ℝ × ℝ, net.IsPlaneDrawing pos) ∧
    IsGreatest {r | RouteRate net sess (fun e => cap e) 1 r} (227 / 228) ∧
    IsLUB {r | RoundRate net sess cap 1 r} 1 ∧
    (∀ (F : Type) [Field F] (n : ℕ),
      ∃ P : Code net sess F (fun _ => n), P.IsLinear ∧ P.InRounds cap (n + 3)) ∧
    ∀ n : ℕ, (227 / 228 : ℝ) < n / (n + 3) ↔ 682 ≤ n :=
  ⟨planar, flow_net, round_net, fun F _ n => linear_code F n, rate_682⟩

section
variable {V E J : Type} [Finite V] [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J]
  [Nonempty J] {N : Net V E} {S : Sess V J}

/-- **Theorem 4.** Coding beats routing if and only if one protocol improves every tight
inequality. Together with paths, this protocol beats routing at all positive capacities and demands
at which no further inequality is tight. -/
theorem theorem2a (hne : ∀ j, S.src j ≠ S.dst j) {C : E → ℝ} (hC : ∀ e, 0 < C e) {w : J → ℝ}
    (hw : ∀ j, 0 < w j) :
    (Gain N S C w ↔ ∃ q u v, 2 ≤ q ∧ Ach N S q u v ∧
      ∀ a b, IsTight N S C w a b → Improves u v a b) ∧
    ∀ q u v, 2 ≤ q → Ach N S q u v → (∀ a b, IsTight N S C w a b → Improves u v a b) →
      ∀ (C' : E → ℝ) (w' : J → ℝ), (∀ e, 0 < C' e) → (∀ j, 0 < w' j) →
        (∀ a b, IsTight N S C' w' a b → IsTight N S C w a b) →
        Beats N S u v C' w' ∧ Gain N S C' w' := by
  refine ⟨gain_iff hne hC hw, fun q u v hq hP h C' w' hC' hw' hsub => ?_⟩
  have := beats_elsewhere hne h hC' hw' hsub
  exact ⟨this, this.gain hq hP (fun j => (hw' j).le) (exists_flow hne (fun e => (hC' e).le) hw')⟩

/-- **Corollary 1.** Finitely many protocols and finitely many vectors of edge lengths settle the
comparison for all positive capacities and demands: a listed protocol together with paths beats
routing, or listed lengths `l` prove that both rates are equal to
`(∑ e, l e * C e) / ∑ j, w j * dist l (src j) (dst j)`. -/
theorem theorem2b (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) :
    ∃ (Ps : Set (ℕ × (E → ℕ) × (J → ℕ))) (Ls : Set (E → ℝ)), Ps.Finite ∧ Ls.Finite ∧
      (∀ p ∈ Ps, 2 ≤ p.1 ∧ Ach N S p.1 p.2.1 p.2.2) ∧ (∀ l ∈ Ls, ∀ e, 0 ≤ l e) ∧
      ∀ (C : E → ℝ) (w : J → ℝ), (∀ e, 0 < C e) → (∀ j, 0 < w j) →
        (∃ p ∈ Ps, Beats N S p.2.1 p.2.2 C w) ∨
        ∃ l ∈ Ls, ∃ r, IsGreatest {r | RouteRate N S C w r} r ∧ IsLUB {r | CodeRate N S C w r} r ∧
          0 < ∑ j, w j * N.dist l (S.src j) (S.dst j) ∧
          r = (∑ e, l e * C e) / ∑ j, w j * N.dist l (S.src j) (S.dst j) :=
  finite_list hne hcon

end

/-- **Theorem 2.** The best routing rate for every capacity `c` of `OZ`, and the exact interval on
which coding beats routing. -/
theorem theorem3 {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest {r | RouteRate net sess (capOZ c) 1 r}
      (min (min ((24 + c) / 60) ((189 + c) / 228)) 1) ∧
    (Gain net sess (capOZ c) 1 ↔ 489 / 14 < c ∧ c < 39) :=
  ⟨flow_capacity hc, gain_capacity hc⟩

/-- **Section VI.** Between the critical capacities, only the distance bound is tight. Hence every
protocol that uses fewer transmissions than the sum of its distances gives a gain on the whole
interval. -/
theorem interval {c : ℝ} (h1 : 489 / 14 < c) (h2 : c < 39) :
    (∀ a b, IsTight net sess (capOZ c) 1 a b →
      ∃ t, 0 < t ∧ (∀ e, a e = t) ∧ ∀ j, b j = t * distN (sess.src j) (sess.dst j)) ∧
    ∀ q u v, 2 ≤ q → Ach net sess q u v →
      ∑ e, u e < ∑ j, distN (sess.src j) (sess.dst j) * v j →
      Beats net sess u v (capOZ c) 1 ∧ Gain net sess (capOZ c) 1 :=
  ⟨fun _ _ h => only_distance h1 h2 h, fun _ _ _ hq hP hs =>
    ⟨short_protocol hs h1 h2, (short_protocol hs h1 h2).gain hq hP (fun _ => zero_le_one)
      ⟨_, flow_capacity (by linarith)⟩⟩⟩

/-- **Theorem 3.** Fans 1 and 2 exchange the fraction `θ` of their local traffic. The best routing
rate, the exact range in which coding beats routing (counting transmissions, and for codes that run
in rounds), and the rates of linear codes with paths over every field. -/
theorem theorem4 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsGreatest {r | RouteRate net exchange (fun e => cap e) (demand θ) r}
      (min (227 / 228) (39 / (28 + 12 * θ))) ∧
    (Gain net exchange (fun e => cap e) (demand θ) ↔ θ < 634 / 681) ∧
    ((∃ r, RoundRate net exchange cap (demand θ) r ∧
      min (227 / 228) (39 / (28 + 12 * θ)) < r) ↔ θ < 634 / 681) ∧
    (θ < 634 / 681 → (227 / 228 : ℝ) < 634 / (634 + 3 * θ) ∧
      ∀ (F : Type) [Field F] (r : ℝ), 0 ≤ r → r < 634 / (634 + 3 * θ) →
        LinRate net exchange F cap (demand θ) r) := by
  have hpos : 0 < 28 + 12 * θ := by linarith
  refine ⟨flow_traffic h0 h1, gain_traffic h0 h1, ?_, fun h => ⟨?_, fun F _ r hr0 hr =>
    linear_traffic F h0 h.le hr0 hr⟩⟩
  · rw [← gain_rounds (demand_nonneg h0 h1) (flow_traffic h0 h1)
      (le_min (by norm_num) (div_nonneg (by norm_num) hpos.le))]
    exact gain_traffic h0 h1
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- **Section VII.** Below the critical fraction, only the distance bound is tight. -/
theorem below_critical {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 634 / 681) :
    ∀ a b, IsTight net exchange (fun e => cap e) (demand θ) a b →
      ∃ t, 0 < t ∧ (∀ e, a e = t) ∧ ∀ j, b j = t * distN (exchange.src j) (exchange.dst j) :=
  fun _ _ h => only_distance' h1 h2 h

/-- **Fewer vertices.** Theorems 1 and 2 hold for the version with 27 vertices and 50 edges. -/
theorem fewer_vertices :
    (∃ pos : Fin 27 → ℝ × ℝ, net27.IsPlaneDrawing pos) ∧
    IsGreatest {r | RouteRate net27 sess27 (fun e => cap27 e) 1 r} (227 / 228) ∧
    IsLUB {r | RoundRate net27 sess27 cap27 1 r} 1 ∧
    (∀ (F : Type) [Field F] (n : ℕ),
      ∃ P : Code net27 sess27 F (fun _ => n), P.IsLinear ∧ P.InRounds cap27 (n + 3)) ∧
    ∀ c : ℝ, 0 ≤ c →
      IsGreatest {r | RouteRate net27 sess27 (withCap cap27 oz27 c) 1 r}
        (min (min ((24 + c) / 60) ((189 + c) / 228)) 1) ∧
      (Gain net27 sess27 (withCap cap27 oz27 c) 1 ↔ 489 / 14 < c ∧ c < 39) :=
  ⟨planar27, curve27.flow_38, curve27.round_38, fun F _ n => linear_code27 F n,
    fun _ hc => ⟨curve27.flow hc, curve27.gain hc⟩⟩

/-- **Formula (1): any number of fans.** The network with `m ≥ 2` fans is planar. Its best routing rate
is `1 - (m - 2) / (4 m (6 m + 1))`, and its coding capacity is one, for arbitrary functions and
alphabets. Over every field, a linear code delivers `n` symbols per session in `n + 3` rounds. For
`m = 3` it is the network of Theorem 1, see `fans_three`. -/
theorem more_fans {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (∃ pos : Vtx m → ℝ × ℝ, (fans m).IsPlaneDrawing pos) ∧
    IsGreatest {r | RouteRate (fans m) (fanSess m) (fun e => fanCap m e) 1 r}
      (1 - (m - 2) / (4 * m * (6 * m + 1))) ∧
    IsLUB {r | RoundRate (fans m) (fanSess m) (fanCap m) 1 r} 1 ∧
    (∀ (F : Type) [Field F] (n : ℕ), ∃ P : Code (fans m) (fanSess m) F (fun _ => n),
      P.IsLinear ∧ P.InRounds (fanCap m) (n + 3)) ∧
    Fintype.card (Vtx m) = 9 * m + 2 ∧ Fintype.card (Edg m) = 17 * m + 1 ∧
    Fintype.card (Ses m) = 6 * m ^ 2 + 2 * m :=
  ⟨⟨_, fan_planar m⟩, fan_flow hm, fan_round hm, fun F _ n => fan_linear_code F hm n, card_vertices,
    card_edges, card_ses⟩

/-- Coding beats routing for all `m ≥ 3`, and the gap is largest for `m = 4`, with the ratio
`200 / 199`. -/
theorem best_fans {m : ℕ} (hm : 2 ≤ m) :
    ((1 - (m - 2) / (4 * m * (6 * m + 1)) : ℝ) < 1 ↔ 3 ≤ m) ∧
    (199 / 200 : ℝ) ≤ 1 - (m - 2) / (4 * m * (6 * m + 1)) ∧
    (1 - ((4 : ℕ) - 2) / (4 * (4 : ℕ) * (6 * (4 : ℕ) + 1)) : ℝ) = 199 / 200 := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 4 * m * (6 * m + 1) := by positivity
  refine ⟨?_, ?_, by norm_num⟩
  · rw [sub_lt_self_iff, div_pos_iff_of_pos_right hpos, sub_pos]
    constructor
    · intro h
      have : 2 < m := by exact_mod_cast h
      omega
    · intro h; exact_mod_cast h
  · have key : 0 ≤ ((m : ℝ) - 4) * (6 * m - 25) := by
      rcases Nat.lt_or_ge m 5 with h | h
      · have h3 : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h3 : (5 : ℝ) ≤ m := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have : ((m : ℝ) - 2) / (4 * m * (6 * m + 1)) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith

/-- Section VI. Every minimizing length is uniform in the open capacity interval. -/
theorem Paper.optimal_interval {c : ℝ} (h1 : 489 / 14 < c) (h2 : c < 39)
    {l : Fin 52 → ℝ} (hl : Paper.Optimal net sess (capOZ c) 1 l) :
    ∃ t, 0 < t ∧ ∀ e, l e = t := by
  have hcon : ∀ j, ∃ p, net.IsPath (sess.src j) p (sess.dst j) := by
    intro j
    obtain ⟨p, hp, _⟩ := (lemma1.1 j).1
    exact ⟨p, hp⟩
  have hc : ∀ e, 0 < capOZ c e := by
    intro e
    unfold capOZ withCap
    split_ifs
    · linarith
    · exact_mod_cast net_basic.2.2.1 e
  have ht := (Paper.tight_iff_optimal net_basic.2.2.2.2.2.1 hcon hc
    (w := 1) (fun _ => zero_lt_one)).mpr ⟨hl, rfl⟩
  obtain ⟨t, hp, he, _⟩ := only_distance h1 h2 ht
  exact ⟨t, hp, he⟩

/-- Section VII. The 72 demands are positive below the breakpoint when θ > 0. -/
theorem Paper.optimal_below_critical {θ : ℝ} (h1 : 0 < θ) (h2 : θ < 634 / 681)
    {l : Fin 52 → ℝ} (hl : Paper.Optimal net exchange (fun e => cap e) (demand θ) l) :
    ∃ t, 0 < t ∧ ∀ e, l e = t := by
  have hne : ∀ j, exchange.src j ≠ exchange.dst j := by decide +kernel
  have hcon : ∀ j, ∃ p, net.IsPath (exchange.src j) p (exchange.dst j) := by
    intro j
    obtain ⟨y, hy, rfl, _⟩ := Critical.representative j
    exact ⟨y.2.1, (carries_star.1 _ (List.mem_map_of_mem (f := fun z : Critical.Row =>
      (⟨z.1, z.2.1, z.2.2 / (1368 : ℝ)⟩ : Part Critical.V Critical.E Critical.J)) hy)).2⟩
  have hc : ∀ e, 0 < (cap e : ℝ) := fun e => by exact_mod_cast net_basic.2.2.1 e
  have hw : ∀ j, 0 < demand θ j := by
    rintro (j | j)
    · simp only [demand, Sum.elim_inl]
      split_ifs <;> linarith
    · exact h1
  have ht := (Paper.tight_iff_optimal hne hcon hc hw).mpr ⟨hl, rfl⟩
  obtain ⟨t, hp, he, _⟩ := only_distance' h1 h2 ht
  exact ⟨t, hp, he⟩

end PlanarGap

/-! Only the standard axioms of Lean are used. -/

#print axioms PlanarGap.lemma1
#print axioms PlanarGap.theorem1
#print axioms PlanarGap.theorem2a
#print axioms PlanarGap.theorem2b
#print axioms PlanarGap.theorem3
#print axioms PlanarGap.interval
#print axioms PlanarGap.theorem4
#print axioms PlanarGap.below_critical
#print axioms PlanarGap.Critical.transition_iff
#print axioms PlanarGap.Critical.unique_weights
#print axioms PlanarGap.fewer_vertices
#print axioms PlanarGap.more_fans
#print axioms PlanarGap.best_fans
#print axioms PlanarGap.fans_three
#print axioms PlanarGap.Paper.optimal_interval
#print axioms PlanarGap.Paper.optimal_below_critical

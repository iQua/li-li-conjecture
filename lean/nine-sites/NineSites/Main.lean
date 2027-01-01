import NineSites.CheckerSound
import NineSites.Extension
import NineSites.FiniteRoutingSeparation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

set_option autoImplicit false

/-!
# Nine coding sites

`price_of_nine` reduces the price inequality for all semimetrics on at most nine sites to the
positive extreme semimetrics on exactly nine sites. `Completeness L` is the statement that a list
of integral tables contains all of these up to relabeling and scaling. It is a hypothesis
in this file. `Topo.Runs.complete` in `Assembly.lean` derives it from the accepted runs.

`routing_of_price` is the flow dual. Together they give `nine_sites`.
-/
namespace NineSites
open Finset

/-- Two sites: the cut separating them. -/
theorem priceOK_two {V : Type} [Fintype V] [DecidableEq V] (hc : Fintype.card V = 2)
    {d : V → V → ℝ} (hd : Semimetric d) (hpos : ∀ x y, x ≠ y → 0 < d x y) : PriceOK d := by
  obtain ⟨u, v, huv, huniv⟩ := card_eq_two.1 (by rwa [card_univ] : (univ : Finset V).card = 2)
  have hcase : ∀ x, x = u ∨ x = v := fun x => by
    have := mem_univ x
    rw [huniv] at this
    simpa using this
  have hsep : ∀ x y, x ≠ y → sep ({u} : Finset V) x y ∧ d x y = d u v := by
    intro x y hne
    rcases hcase x with rfl | rfl <;> rcases hcase y with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨by simp [sep, huv.symm], rfl⟩
    · exact ⟨by simp [sep, huv.symm], hd.symm _ _⟩
    · exact absurd rfl hne
  refine priceOK_of_signed (κ := Unit) hd hpos (fun _ => {u}) (fun _ => d u v) 1 one_pos ?_ ?_
  · intro s t h
    simp [(hsep s t h.1).1, (hsep s t h.1).2]
  · intro x y h B f hB hf _
    obtain ⟨h1, h2⟩ := hsep x y h.1
    have hx : x ∈ side ({u} : Finset V) x := by unfold side; split_ifs with hx <;> simp_all
    have hy : y ∉ side ({u} : Finset V) x := by
      unfold side
      unfold sep at h1
      split_ifs with hx
      · tauto
      · simp only [mem_compl]; tauto
    have a1 := hf (side {u} x, true) hx hy
    have a2 := hf (side {u} x, false) hx hy
    simp only [univ_unique, sum_const, card_singleton, one_smul, if_pos h1, h2, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [a1.2, a2.1]) (hpos u v huv).le

/-- It suffices to treat positive extreme semimetrics on exactly nine sites. -/
theorem price_of_nine
    (H : ∀ D : Fin 9 → Fin 9 → ℝ, Extreme D → (∀ x y, x ≠ y → 0 < D x y) → PriceOK D)
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V ≤ 9)
    (d : V → V → ℝ) (hd : Semimetric d) : PriceOK d := by
  intro I τ _ _ _ P
  refine priceIneq_of_extreme P (fun d hd => ?_) d hd
  obtain ⟨W, π, d', hπ, hd', hpos, hdd⟩ := exists_quotient hd
  classical
  haveI : Fintype W := Fintype.ofSurjective π hπ
  have hW : Fintype.card W ≤ 9 := (Fintype.card_le_of_surjective π hπ).trans hV
  have key : PriceOK d' := by
    by_cases h3 : 3 ≤ Fintype.card W
    · obtain ⟨D, ι, h1, h2, h4⟩ := extend_to_nine (9 - Fintype.card W) W d' hd' hpos h3 (by omega)
      have := (H D h1 h2).comap ι
      have e : (fun x y => D (ι x) (ι y)) = d' := by ext x y; rw [h4]
      rwa [e] at this
    by_cases h2 : Fintype.card W = 2
    · exact priceOK_two h2 hd'.semi hpos
    · exfalso
      refine hd'.ne ?_
      haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      ext x y
      rw [Subsingleton.elim x y, hd'.semi.self]
      rfl
  have := key.comap π I τ P
  have e : (fun x y => d' (π x) (π y)) = d := by ext x y; rw [hdd]
  rwa [e] at this

theorem PriceOK.smul {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ} (h : PriceOK d)
    {c : ℝ} (hc : 0 ≤ c) : PriceOK fun x y => c * d x y := by
  intro I τ _ _ _ P
  have := mul_le_mul_of_nonneg_left (h I τ P) hc
  unfold Protocol.PriceIneq
  simpa only [mul_sum, mul_assoc] using this

/-- The list `L` contains every positive extreme semimetric on nine sites, up to relabeling and
scaling. -/
def Completeness (L : Set Checker.Table) : Prop :=
  ∀ D : Fin 9 → Fin 9 → ℝ, Extreme D → (∀ x y, x ≠ y → 0 < D x y) →
    ∃ T ∈ L, ∃ (σ : Fin 9 ≃ Fin 9) (c : ℝ), 0 < c ∧ ∀ x y, D x y = c * Checker.dist T (σ x) (σ y)

/-- **All prices.** -/
theorem price_of_list {L : Set Checker.Table} (hL : Completeness L)
    (hpay : ∀ T ∈ L, PriceOK (Checker.dist T))
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V ≤ 9)
    (d : V → V → ℝ) (hd : Semimetric d) : PriceOK d := by
  refine price_of_nine (fun D h1 h2 => ?_) hV d hd
  obtain ⟨T, hT, σ, c, hc, e⟩ := hL D h1 h2
  have := ((hpay T hT).comap σ).smul hc.le
  have e' : (fun x y => c * Checker.dist T (σ x) (σ y)) = D := by ext x y; rw [e]
  rwa [e'] at this

section Routing
variable {U V I τ : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype I] [Fintype τ] [LinearOrder τ]

open Classical in
/-- **Flow duality.** Suppose the price inequality holds for all semimetrics on the coding sites
`V`. Place these sites in an undirected network `G` on `U` and send each transmission along a
walk of `G`. If the total cost carried by every edge is within its capacity, then the message
rates are fractionally routable within the same capacities: there is a finite probability
mixture of path systems whose expected load is at most the capacity on every edge. -/
theorem routing_of_price (hprice : ∀ d : V → V → ℝ, Semimetric d → PriceOK d)
    (P : Protocol V I τ) (G : SimpleGraph U) (ι : V → U)
    (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) :
    (∀ i, ¬ G.Reachable (ι (P.src i)) (ι (P.dst i)) → P.rate i = 0) ∧
    ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ)
      (route : B → ∀ i : {i // G.Reachable (ι (P.src i)) (ι (P.dst i))},
        G.Path (ι (P.src i.1)) (ι (P.dst i.1))),
      (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b = 1 ∧
      ∀ e, ∑ b, weight b * ∑ i, ((route b i).1.edges.count e : ℝ) * P.rate i.1 ≤ cap e := by
  have hz : ∀ i, ¬ G.Reachable (ι (P.src i)) (ι (P.dst i)) → P.rate i = 0 := by
    let d : V → V → ℝ := fun x y => if G.Reachable (ι x) (ι y) then 0 else 1
    have hd : Semimetric d := by
      refine ⟨fun x => by simp [d], fun x y => by simp only [d, G.reachable_comm], fun x y z => ?_⟩
      simp only [d]
      by_cases h1 : G.Reachable (ι x) (ι y) <;> by_cases h2 : G.Reachable (ι y) (ι z)
      · simp [h1, h2, h1.trans h2]
      · simp only [h1, h2, if_true, if_false]; split_ifs <;> norm_num
      · simp only [h1, h2, if_true, if_false]; split_ifs <;> norm_num
      · simp only [h1, h2, if_false]; split_ifs <;> norm_num
    have h := hprice d hd I τ P
    unfold Protocol.PriceIneq at h
    rw [sum_eq_zero (s := (univ : Finset τ)) (fun t _ => by simp [d, (walk t).reachable])] at h
    have hnn : ∀ i ∈ (univ : Finset I), 0 ≤ d (P.src i) (P.dst i) * P.rate i := fun i _ =>
      mul_nonneg (hd.nonneg _ _) (P.rate_nonneg i)
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h (sum_nonneg hnn)) i (mem_univ i)
    simpa [d, hi] using this
  refine ⟨hz, ?_⟩
  let J := {i // G.Reachable (ι (P.src i)) (ι (P.dst i))}
  let R := ∀ i : J, G.Path (ι (P.src i.1)) (ι (P.dst i.1))
  let load : R → Sym2 U → ℝ := fun r e => ∑ i, ((r i).1.edges.count e : ℝ) * P.rate i.1
  refine FractionalRouting.exists_fractional_mixture load cap fun w hw => ?_
  -- shortest paths
  let len : ∀ {x y : U}, G.Walk x y → ℝ := fun p => (p.edges.map w).sum
  have hlen0 : ∀ {x y : U} (p : G.Walk x y), 0 ≤ len p := fun p =>
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact hw e)
  have hcount : ∀ {x y : U} (p : G.Walk x y), len p = ∑ e, w e * (p.edges.count e : ℝ) := by
    intro x y p
    simp only [len]
    rw [sum_list_map_count]
    rw [← sum_subset (subset_univ p.edges.toFinset)]
    · exact sum_congr rfl fun e _ => by rw [nsmul_eq_mul, mul_comm]
    · intro e _ he
      rw [List.count_eq_zero_of_not_mem (by simpa using he)]
      simp
  have hbyp : ∀ {x y : U} (p : G.Walk x y), len p.bypass ≤ len p := by
    intro x y p
    simp only [len]
    exact List.Sublist.sum_le_sum (p.edges_bypass_sublist_edges.map w)
      (by simp only [List.mem_map]; rintro _ ⟨e, _, rfl⟩; exact hw e)
  have hmin : ∀ x y : U, G.Reachable x y → ∃ p : G.Path x y, ∀ q : G.Walk x y, len p.1 ≤ len q := by
    intro x y h
    obtain ⟨q0⟩ := h
    haveI : Nonempty (G.Path x y) := ⟨q0.toPath⟩
    obtain ⟨p, hp⟩ := Finite.exists_min (fun p : G.Path x y => len p.1)
    exact ⟨p, fun q => (hp q.toPath).trans (hbyp q)⟩
  let K : ℝ := ∑ e, w e
  have hK0 : 0 ≤ K := sum_nonneg fun e _ => hw e
  have hpK : ∀ {x y : U} (p : G.Path x y), len p.1 ≤ K := by
    intro x y p
    rw [hcount]
    refine sum_le_sum fun e _ => ?_
    have h1 : p.1.edges.count e ≤ 1 := List.nodup_iff_count_le_one.1 p.2.isTrail.edges_nodup e
    have h2 : (p.1.edges.count e : ℝ) ≤ 1 := by exact_mod_cast h1
    exact mul_le_of_le_one_right (hw e) h2
  let δ : U → U → ℝ := fun x y => if h : G.Reachable x y then len (hmin x y h).choose.1 else K
  have hδ : ∀ {x y : U} (q : G.Walk x y), δ x y ≤ len q := by
    intro x y q
    have h : G.Reachable x y := ⟨q⟩
    simp only [δ, dif_pos h]
    exact (hmin x y h).choose_spec q
  have hδeq : ∀ x y (h : G.Reachable x y), ∃ p : G.Path x y, δ x y = len p.1 := by
    intro x y h
    exact ⟨(hmin x y h).choose, by simp only [δ, dif_pos h]⟩
  have hδ0 : ∀ x y, 0 ≤ δ x y := by
    intro x y
    by_cases h : G.Reachable x y
    · obtain ⟨p, hp⟩ := hδeq x y h
      rw [hp]; exact hlen0 _
    · simp only [δ, dif_neg h]; exact hK0
  have hδK : ∀ x y, δ x y ≤ K := by
    intro x y
    by_cases h : G.Reachable x y
    · obtain ⟨p, hp⟩ := hδeq x y h
      rw [hp]; exact hpK p
    · simp only [δ, dif_neg h]; exact le_rfl
  have hrev : ∀ x y, δ x y ≤ δ y x := by
    intro x y
    by_cases h : G.Reachable y x
    · obtain ⟨p, hp⟩ := hδeq y x h
      rw [hp]
      refine (hδ p.1.reverse).trans (le_of_eq ?_)
      simp only [len, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]
    · have h' : ¬ G.Reachable x y := fun h' => h h'.symm
      simp only [δ, dif_neg h, dif_neg h']; exact le_rfl
  have hδm : Semimetric fun x y : V => δ (ι x) (ι y) := by
    refine ⟨fun x => ?_, fun x y => le_antisymm (hrev _ _) (hrev _ _), fun x y z => ?_⟩
    · refine le_antisymm ((hδ (SimpleGraph.Walk.nil)).trans (by simp [len])) (hδ0 _ _)
    · by_cases h1 : G.Reachable (ι x) (ι y) <;> by_cases h2 : G.Reachable (ι y) (ι z)
      · obtain ⟨p, hp⟩ := hδeq _ _ h1
        obtain ⟨q, hq⟩ := hδeq _ _ h2
        simp only [hp, hq]
        refine (hδ (p.1.append q.1)).trans (le_of_eq ?_)
        simp only [len, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]
      · have : δ (ι y) (ι z) = K := by simp only [δ, dif_neg h2]
        have := hδK (ι x) (ι z); have := hδ0 (ι x) (ι y); linarith
      · have : δ (ι x) (ι y) = K := by simp only [δ, dif_neg h1]
        have := hδK (ι x) (ι z); have := hδ0 (ι y) (ι z); linarith
      · have : δ (ι x) (ι y) = K := by simp only [δ, dif_neg h1]
        have := hδK (ι x) (ι z); have := hδ0 (ι y) (ι z); linarith
  have hP := hprice _ hδm I τ P
  unfold Protocol.PriceIneq at hP
  choose r hr using fun i : J => hδeq _ _ i.2
  refine ⟨r, ?_⟩
  have e1 : ∑ e, w e * load r e = ∑ i : J, δ (ι (P.src i.1)) (ι (P.dst i.1)) * P.rate i.1 := by
    simp only [load, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [hr i, hcount, sum_mul]
    exact sum_congr rfl fun e _ => by ring
  have e2 : ∑ i : J, δ (ι (P.src i.1)) (ι (P.dst i.1)) * P.rate i.1 =
      ∑ i, δ (ι (P.src i)) (ι (P.dst i)) * P.rate i := by
    rw [← sum_filter_add_sum_filter_not univ
      (fun i => G.Reachable (ι (P.src i)) (ι (P.dst i))), sum_eq_zero
      (s := filter (fun i => ¬ G.Reachable (ι (P.src i)) (ι (P.dst i))) univ)
      (fun i hi => by rw [hz i (by simpa using hi), mul_zero]), add_zero]
    exact (sum_subtype (filter (fun i => G.Reachable (ι (P.src i)) (ι (P.dst i))) univ)
      (fun i => by simp) (fun i => δ (ι (P.src i)) (ι (P.dst i)) * P.rate i)).symm
  have e3 : ∑ t, δ (ι (P.tail t)) (ι (P.head t)) * P.cost t ≤ ∑ e, w e * cap e := by
    calc _ ≤ ∑ t, len (walk t) * P.cost t :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hδ (walk t)) (P.cost_nonneg t)
      _ = ∑ e, w e * ∑ t, ((walk t).edges.count e : ℝ) * P.cost t := by
          simp only [mul_sum, hcount, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun e _ => sum_congr rfl fun t _ => by ring
      _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcap e) (hw e)
  rw [e1, e2]
  exact hP.trans e3

open Classical in
/-- **Nine sites, conditional form.** Assume that `L` contains all positive extreme semimetrics
on nine sites and that each of its members satisfies the price inequality. Then a zero-error
protocol with at most nine coding sites, placed anywhere in an undirected network and using
forwarding elsewhere, never carries more than fractional routing. -/
theorem nine_sites {L : Set Checker.Table} (hL : Completeness L)
    (hpay : ∀ T ∈ L, PriceOK (Checker.dist T)) (hV : Fintype.card V ≤ 9)
    (P : Protocol V I τ) (G : SimpleGraph U) (ι : V → U)
    (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) :
    (∀ i, ¬ G.Reachable (ι (P.src i)) (ι (P.dst i)) → P.rate i = 0) ∧
    ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ)
      (route : B → ∀ i : {i // G.Reachable (ι (P.src i)) (ι (P.dst i))},
        G.Path (ι (P.src i.1)) (ι (P.dst i.1))),
      (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b = 1 ∧
      ∀ e, ∑ b, weight b * ∑ i, ((route b i).1.edges.count e : ℝ) * P.rate i.1 ≤ cap e :=
  routing_of_price (fun d hd => price_of_list hL hpay hV d hd) P G ι walk cap hcap

end Routing

end NineSites

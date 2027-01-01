import NineSites.Complete

set_option autoImplicit false

/-!
# The coding region and the routing region

The main theorem as an equality of regions. The part that needs the nine sites is
`vanishing_error_nine`. Here we add the other inclusion, which holds for every network: rates that
can be routed are attained, in the limit, by protocols with zero error. Each message is divided into
one part for every path system of the routing, and each part is sent along its path.
-/
namespace NineSites
open Finset Filter

variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I]

open Classical in
/-- Limits of the rates of protocols with zero error. The protocol `P k` runs for `N k` units of
time, and its load on every edge is at most `N k` times the capacity. -/
def zeroErrorRegion (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (cap : Sym2 U → ℝ) :
    Set (I → ℝ) :=
  {R | ∃ (τ : ℕ → Type) (_ : ∀ k, Fintype (τ k)) (_ : ∀ k, LinearOrder (τ k))
      (P : ∀ k, Protocol V I (τ k)) (N : ℕ → ℝ)
      (walk : ∀ k t, G.Walk (ι ((P k).tail t)) (ι ((P k).head t))),
    (∀ k, (P k).src = src ∧ (P k).dst = dst) ∧ (∀ k, 1 ≤ N k) ∧
    (∀ k e, ∑ t, ((walk k t).edges.count e : ℝ) * (P k).cost t ≤ N k * cap e) ∧
    ∀ i, Tendsto (fun k => (P k).rate i / N k) atTop (nhds (R i))}

open Classical in
/-- Limits of the rates of randomized protocols whose probability of any mistake tends to zero. -/
def vanishingErrorRegion (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (cap : Sym2 U → ℝ) :
    Set (I → ℝ) :=
  {R | ∃ (τ : ℕ → Type) (_ : ∀ k, Fintype (τ k)) (_ : ∀ k, LinearOrder (τ k))
      (P : ∀ k, Scheme V I (τ k)) (N : ℕ → ℝ)
      (walk : ∀ k t, G.Walk (ι ((P k).tail t)) (ι ((P k).head t))),
    (∀ k, (P k).src = src ∧ (P k).dst = dst) ∧ (∀ k, 1 ≤ N k) ∧
    (∀ k e, ∑ t, ((walk k t).edges.count e : ℝ) * (P k).cost t ≤ N k * cap e) ∧
    (∀ i, Tendsto (fun k => (P k).rate i / N k) atTop (nhds (R i))) ∧
    Tendsto (fun k => (P k).success) atTop (nhds 1)}

open Classical in
/-- The rates that can be routed. -/
def routingRegion (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (cap : Sym2 U → ℝ) :
    Set (I → ℝ) := {R | (∀ i, 0 ≤ R i) ∧ Routable G ι src dst R cap}

/-! ### A protocol with zero error is a randomized protocol that never errs -/

/-- One seed, and every guess is right. -/
def Protocol.toScheme {τ : Type} [LinearOrder τ] (P : Protocol V I τ) : Scheme V I τ where
  src := P.src
  dst := P.dst
  Msg := P.Msg
  tail := P.tail
  head := P.head
  Sym := P.Sym
  Seed := Unit
  prob _ := 1
  prob_nonneg _ := zero_le_one
  prob_sum := by simp
  enc _ := P.enc
  causal _ := P.causal
  guess _ i ω := ω i
  view _ := P.decode

omit [Fintype V] in
theorem Protocol.toScheme_success {τ : Type} [LinearOrder τ] (P : Protocol V I τ) :
    P.toScheme.success = 1 := by
  classical
  have h : P.toScheme.good () = univ := eq_univ_iff_forall.2 fun ω =>
    (Scheme.mem_good _).2 fun i => rfl
  have hN : (Fintype.card (∀ i, P.toScheme.Msg i) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold Scheme.success
  refine (Fintype.sum_unique (ι := Unit) _).trans ?_
  change (1 : ℝ) * (((P.toScheme.good ()).card : ℝ) / _) = 1
  rw [h, card_univ, one_mul]
  convert div_self hN

omit [Fintype U] [Fintype V] in
theorem zero_subset_vanishing (G : SimpleGraph U) (ι : V → U) (src dst : I → V)
    (cap : Sym2 U → ℝ) : zeroErrorRegion G ι src dst cap ⊆ vanishingErrorRegion G ι src dst cap := by
  rintro R ⟨τ, h1, h2, P, N, walk, hs, hN, hcap, hR⟩
  refine ⟨τ, h1, h2, fun k => (P k).toScheme, N, walk, hs, hN, hcap, hR, ?_⟩
  simp only [Protocol.toScheme_success]
  exact tendsto_const_nhds

/-! ### Routing is a way of coding -/

/-- The size of an alphabet for `x` nats. -/
noncomputable def size (x : ℝ) : ℕ := ⌊Real.exp x⌋₊

theorem size_pos {x : ℝ} (hx : 0 ≤ x) : 0 < size x := Nat.floor_pos.2 (Real.one_le_exp hx)

theorem size_zero : size 0 = 1 := by simp [size]

theorem log_size_le {x : ℝ} (hx : 0 ≤ x) : Real.log (size x) ≤ x := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast size_pos hx)]
  exact Nat.floor_le (Real.exp_pos x).le

theorem le_log_size {x : ℝ} (hx : 0 ≤ x) : x - Real.log 2 ≤ Real.log (size x) := by
  have h1 : (1 : ℝ) ≤ size x := by exact_mod_cast size_pos hx
  have h2 : Real.exp x < size x + 1 := Nat.lt_floor_add_one _
  have h3 : Real.exp x ≤ 2 * size x := by linarith
  have h4 := Real.log_le_log (Real.exp_pos x) h3
  rw [Real.log_exp, Real.log_mul two_ne_zero (by linarith)] at h4
  linarith

/-- The protocol that sends the part `b` of message `i`, of `x b i` nats, in one symbol from the
source to the destination. -/
noncomputable def sendParts {B S : Type} [Fintype B] [LinearOrder (B × S)] (src dst : I → V)
    (emb : S → I) (x : B → I → ℝ) (hx : ∀ b i, 0 ≤ x b i)
    (hS : ∀ i, (∃ s, emb s = i) ∨ ∀ b, x b i = 0) : Protocol V I (B × S) where
  src := src
  dst := dst
  Msg i := ∀ b, Fin (size (x b i))
  msgFintype i := by classical exact inferInstance
  msgNonempty i := ⟨fun b => ⟨0, size_pos (hx b i)⟩⟩
  tail t := src (emb t.2)
  head t := dst (emb t.2)
  Sym t := Fin (size (x t.1 (emb t.2)))
  enc t ω := ω (emb t.2) t.1
  causal t ω ν h _ := by rw [h _ rfl]
  decode i ω ν _ h := by
    funext b
    rcases hS i with ⟨s, rfl⟩ | h0
    · exact h (b, s) rfl
    · have h1 : size (x b i) = 1 := by rw [h0 b, size_zero]
      exact Fin.ext (by have := (ω i b).2; have := (ν i b).2; omega)

omit [Fintype V] in
theorem routing_subset_zero (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (cap : Sym2 U → ℝ) :
    routingRegion G ι src dst cap ⊆ zeroErrorRegion G ι src dst cap := by
  classical
  rintro R ⟨hR0, h0, B, hB, weight, route, hw0, hw1, hload⟩
  let S := {i // G.Reachable (ι (src i)) (ι (dst i))}
  let ord : LinearOrder (B × S) := LinearOrder.lift' (Fintype.equivFin (B × S)) (Equiv.injective _)
  let x : ℕ → B → I → ℝ := fun k b i => (k + 1) * (weight b * R i)
  have hx : ∀ k b i, 0 ≤ x k b i := fun k b i =>
    mul_nonneg (by positivity) (mul_nonneg (hw0 b) (hR0 i))
  have hS : ∀ k i, (∃ s : S, s.1 = i) ∨ ∀ b, x k b i = 0 := fun k i => by
    by_cases h : G.Reachable (ι (src i)) (ι (dst i))
    · exact Or.inl ⟨⟨i, h⟩, rfl⟩
    · exact Or.inr fun b => by simp only [x, h0 i h, mul_zero]
  let P : ℕ → Protocol V I (B × S) := fun k => sendParts src dst Subtype.val (x k) (hx k) (hS k)
  have hrate : ∀ k i, (P k).rate i = ∑ b, Real.log (size (x k b i)) := fun k i => by
    have h1 : Fintype.card ((P k).Msg i) = ∏ b, size (x k b i) := by
      have h2 : Fintype.card (∀ b, Fin (size (x k b i))) = ∏ b, size (x k b i) := by
        rw [Fintype.card_pi]; exact prod_congr rfl fun b _ => Fintype.card_fin _
      rw [← h2]
      exact Fintype.card_congr (Equiv.refl _)
    unfold Protocol.rate
    rw [h1, Nat.cast_prod, Real.log_prod]
    exact fun b _ => by exact_mod_cast (size_pos (hx k b i)).ne'
  have hsum : ∀ k i, ∑ b, x k b i = (k + 1) * R i := fun k i => by
    simp only [x]
    rw [← mul_sum, ← sum_mul, hw1, one_mul]
  refine ⟨fun _ => B × S, fun _ => inferInstance, fun _ => ord, P, fun k => k + 1,
    fun k t => (route t.1 t.2).1, fun k => ⟨rfl, rfl⟩, fun k => by simp, fun k e => ?_, fun i => ?_⟩
  · have hcost : ∀ t, (P k).cost t ≤ x k t.1 t.2.1 := fun t => by
      have h1 : Fintype.card ((P k).Sym t) = size (x k t.1 t.2.1) := Fintype.card_fin _
      unfold Protocol.cost
      rw [h1]; exact log_size_le (hx _ _ _)
    calc _ ≤ ∑ t : B × S, ((route t.1 t.2).1.edges.count e : ℝ) * x k t.1 t.2.1 :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hcost t) (Nat.cast_nonneg _)
      _ = (k + 1) * ∑ b, weight b * ∑ s : S, ((route b s).1.edges.count e : ℝ) * R s.1 := by
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ => by simp only [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hload e) (by positivity)
  · have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
    have h1 : ∀ k, (P k).rate i / (k + 1) ≤ R i := fun k => by
      rw [div_le_iff₀ (hk k), hrate, mul_comm, ← hsum]
      exact sum_le_sum fun b _ => log_size_le (hx k b i)
    have h2 : ∀ k : ℕ, R i - (Fintype.card B * Real.log 2) * (1 / ((k : ℝ) + 1)) ≤
        (P k).rate i / (k + 1) := fun k => by
      rw [le_div_iff₀ (hk k), hrate, sub_mul, mul_assoc, one_div_mul_cancel (hk k).ne', mul_one,
        mul_comm (R i), ← hsum]
      have : ∑ b : B, (x k b i - Real.log 2) ≤ ∑ b, Real.log (size (x k b i)) :=
        sum_le_sum fun b _ => le_log_size (hx k b i)
      rwa [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h2 h1
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Fintype.card B * Real.log 2)
    simpa using tendsto_const_nhds.sub this

/-- **Coding region equals routing region.** Suppose the programs have accepted a list of points and
a list of tables. With at most nine coding sites, the coding region equals the routing region, for
zero error and for vanishing error. -/
theorem coding_eq_routing_nine {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) (hV : Fintype.card V ≤ 9) (G : SimpleGraph U) (ι : V → U)
    (src dst : I → V) (cap : Sym2 U → ℝ) :
    zeroErrorRegion G ι src dst cap = routingRegion G ι src dst cap ∧
      vanishingErrorRegion G ι src dst cap = routingRegion G ι src dst cap := by
  have h1 : vanishingErrorRegion G ι src dst cap ⊆ routingRegion G ι src dst cap := by
    rintro R ⟨τ, i1, i2, P, N, walk, hs, hN, hcap, hR, hsucc⟩
    refine ⟨fun i => ge_of_tendsto' (hR i) fun k => div_nonneg (Real.log_natCast_nonneg _)
      (zero_le_one.trans (hN k)), ?_⟩
    exact vanishing_error_nine h hV G ι src dst R cap τ P (fun k => (hs k).1) (fun k => (hs k).2) N hN
      walk hcap hR hsucc
  have h2 := zero_subset_vanishing G ι src dst cap
  have h3 := routing_subset_zero G ι src dst cap
  exact ⟨(h2.trans h1).antisymm h3, h1.antisymm (h3.trans h2)⟩

end NineSites

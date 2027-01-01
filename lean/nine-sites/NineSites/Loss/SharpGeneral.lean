import NineSites.Loss.SharpSigned

set_option autoImplicit false

/-!
# The charge of a general certificate

A residual splits without a loss when all hidden messages belong to one side, because the other side
is then replayed. Together with the signs of the coefficients this gives the charge of a row that
`rowCost` computes.
-/
namespace NineSites
open Finset

namespace Noisy
variable {V I τ : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype τ] [LinearOrder τ]
  (P : Noisy V I τ)

/-- **Free splitting.** No link of `F` crosses `T`. Every hidden message has both ends in `T`, or it
ends at a site that receives only known symbols and has only known messages. Then the residual is
that of the side `T`. -/
theorem G_inside {F U : V → V → Prop} (T : Finset V) (hF : ∀ x y, F x y → (x ∈ T ↔ y ∈ T))
    (hU : ∀ x y, U x y → (x ∈ T ∧ y ∈ T) ∨ ∀ z, ¬ F z y ∧ ¬ U y z) :
    P.G F U ≤ P.G (on F T) (on U T) := by
  classical
  refine sub_le_sub_left ?_ _
  have key := P.h_det (A := P.known U) (A' := P.known (on U T)) (T := P.shown F)
    (T' := P.shown (on F T)) fun ω ν H => ?_
  · rw [← key]
    exact P.h_mono subset_union_right subset_union_right
  · -- messages with a known or an idle destination
    have h1 : ∀ i, ¬ on U T (P.src i) (P.dst i) → P.msg i ω = P.msg i ν := by
      intro i hi
      by_cases h : U (P.src i) (P.dst i)
      · have h2 := (hU _ _ h).resolve_left fun h2 => hi ⟨h, h2⟩
        exact P.decode i ω ν (fun j hj => H.1 j (by rw [mem_known, hj]; exact (h2 _).2))
          fun u hu => H.2 u (by rw [mem_shown, hu]; exact (h2 _).1)
      · exact H.1 i (by rwa [mem_known])
    have hr := P.replay T ω ν (fun _ => True) (fun _ _ _ _ => trivial)
      (fun i hi => h1 i fun h => hi h.2.1)
      (fun v _ hcv => H.2 v (by rw [mem_shown]; exact fun h => hcv (hF _ _ h)))
    refine ⟨fun i hi => h1 i (by simpa using hi), fun t ht => ?_⟩
    simp only [mem_shown, on] at ht
    by_cases h2 : P.tail t ∈ T ∧ P.head t ∈ T
    · exact H.2 t (by simp only [mem_shown]; tauto)
    · exact hr t (Or.inl trivial) (by tauto)

end Noisy

namespace Checker
namespace Lossy

section Values
variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

theorem inside_sound {F U T : Nat} (h : inside F U T = true) (x y : Fin 9) (hU : rel U x y) :
    (x ∈ toSet T ∧ y ∈ toSet T) ∨ ∀ z, ¬ rel F z y ∧ ¬ rel U y z := by
  simp only [inside, idle, all9_iff, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hU : pm U x y = true := hU
  rcases h x y with (h | h) | h
  · rw [hU] at h; exact absurd h (by simp)
  · exact Or.inl ⟨mem_toSet.2 h.1, mem_toSet.2 h.2⟩
  · exact Or.inr fun z => ⟨by unfold rel; rw [(h z).1]; simp, by unfold rel; rw [(h z).2]; simp⟩

/-- One splitting of a positive multiple of a residual. -/
theorem split_ge (P : Noisy (Fin 9) I τ) {F U T : Nat}
    (hF : (F == (F &&& sq T) ||| (F &&& sq (511 ^^^ T))) = true) :
    P.G (rel (F &&& sq T)) (rel (U &&& sq T)) +
        P.G (rel (F &&& sq (511 ^^^ T))) (rel (U &&& sq (511 ^^^ T))) ≤ P.G (rel F) (rel U) ∧
      P.G (rel F) (rel U) ≤ P.G (rel (F &&& sq T)) (rel (U &&& sq T)) +
        P.G (rel (F &&& sq (511 ^^^ T))) (rel (U &&& sq (511 ^^^ T))) +
        ((if inside F U T || inside F U (511 ^^^ T) then 0 else 1 : ℕ) : ℝ) * P.loss := by
  have hcross : ∀ x y, rel F x y → (x ∈ toSet T ↔ y ∈ toSet T) := by
    intro x y hxy
    rw [beq_iff_eq.1 hF, rel_or] at hxy
    rcases hxy with h | h
    · rw [rel_on] at h; exact iff_of_true h.2.1 h.2.2
    · rw [rel_on, toSet_compl] at h
      exact iff_of_false (by simpa using h.2.1) (by simpa using h.2.2)
  have hs := P.G_split (U := rel U) (toSet T) hcross
  have n1 := P.G_nonneg (Noisy.on (rel F) (toSet T)) (Noisy.on (rel U) (toSet T))
  have n2 := P.G_nonneg (Noisy.on (rel F) (toSet T)ᶜ) (Noisy.on (rel U) (toSet T)ᶜ)
  rw [rel_on, rel_on, rel_on, rel_on, toSet_compl]
  refine ⟨hs.1, ?_⟩
  split_ifs with h
  · rw [Nat.cast_zero, zero_mul, add_zero]
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · linarith [P.G_inside _ hcross (inside_sound h)]
    · have := P.G_inside (toSet T)ᶜ (fun x y h => by
        simp only [mem_compl]; exact not_congr (hcross x y h))
        (fun x y hxy => by rw [← toSet_compl]; exact inside_sound h x y hxy)
      linarith
  · rw [Nat.cast_one, one_mul]; exact hs.2

theorem splitTerms_ge (P : Noisy (Fin 9) I τ) (a : Int) :
    ∀ (cs : List Nat) (F U : Nat) (ts : List Term), splitTerms a cs F U = some ts →
      (a : ℝ) * P.G (rel F) (rel U) - ((a.toNat * splitCost cs F U : ℕ) : ℝ) * P.loss ≤
        tsum (keyVal P) ts
  | [], F, U, ts, h => by
    simp only [splitTerms] at h
    split_ifs at h with hU
    simp only [Option.some.injEq] at h
    subst h
    simp only [all9_iff, Bool.not_eq_true'] at hU
    rw [P.G_eq_zero (fun x y h => by unfold rel at h; rw [hU x y] at h; exact absurd h (by simp))]
    simp [splitCost]
  | T :: cs, F, U, ts, h => by
    simp only [splitTerms] at h
    by_cases hF : (F == (F &&& sq T) ||| (F &&& sq (511 ^^^ T))) = true
    swap
    · rw [ite_eq_right hF] at h; exact absurd h (by simp)
    rw [ite_eq_left hF] at h
    have hs := split_ge P (U := U) hF
    set c : ℕ := if inside F U T || inside F U (511 ^^^ T) then 0 else 1 with hc
    have hs' : (a : ℝ) * P.G (rel F) (rel U) - ((a.toNat * c : ℕ) : ℝ) * P.loss ≤
        a * P.G (rel (F &&& sq T)) (rel (U &&& sq T)) +
          a * P.G (rel (F &&& sq (511 ^^^ T))) (rel (U &&& sq (511 ^^^ T))) := by
      rcases le_total 0 a with h0 | h0
      · have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h0
        have h2 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
        have := mul_le_mul_of_nonneg_left hs.2 h1
        rw [Nat.cast_mul, h2]
        linarith
      · have h1 : (a : ℝ) ≤ 0 := by exact_mod_cast h0
        have := mul_le_mul_of_nonpos_left hs.1 h1
        rw [Int.toNat_of_nonpos h0, zero_mul, Nat.cast_zero, zero_mul]
        linarith
    have e : ((a.toNat * splitCost (T :: cs) F U : ℕ) : ℝ) * P.loss =
        ((a.toNat * c : ℕ) : ℝ) * P.loss +
          ((a.toNat * splitCost cs (F &&& sq (511 ^^^ T)) (U &&& sq (511 ^^^ T)) : ℕ) : ℝ) *
            P.loss := by
      simp only [splitCost, ← hc]
      push_cast
      ring
    rw [e]
    split_ifs at h with hU0
    · have ih := splitTerms_ge P a cs _ _ ts h
      have h0 : P.G (rel (F &&& sq T)) (rel (U &&& sq T)) = 0 := by
        rw [beq_iff_eq.1 hU0]
        exact P.G_eq_zero fun x y h => by simp [rel, pm] at h
      rw [h0, mul_zero, zero_add] at hs'
      linarith
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := splitTerms_ge P a cs _ _ r hr
      rw [tsum_cons]
      simp only [keyVal]
      linarith

variable {L : Nat}

theorem residualTerms_ge (P : Noisy (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t))
    {a : Int} {F U : Nat} {cs : List Nat} {ts : List Term}
    (h : residualTerms L a F U cs = some ts) :
    (a : ℝ) * P.G (rel F) (rel U) - ((residualCost L a F U cs : ℕ) : ℝ) * P.loss ≤
      tsum (keyVal P) ts := by
  have h0 := P.loss_nonneg
  unfold residualTerms at h
  unfold residualCost
  by_cases hF : (F == L) = true
  · rw [ite_eq_left hF] at h ⊢
    simp only [Option.some.injEq] at h
    subst h
    rw [beq_iff_eq.1 hF, rateTerms_val]
    have := P.G_all (U := rel U) hL
    split_ifs with hU
    · have hU' : ∀ x y, ¬ rel U x y := fun x y h => by
        rw [beq_iff_eq.1 hU] at h; simp [rel, pm] at h
      have h1 : P.hidden (rel U) = 0 := by
        unfold Noisy.hidden
        exact sum_eq_zero fun i _ => if_neg (hU' _ _)
      rw [P.G_eq_zero hU', h1]
      simp
    · rcases le_total 0 a with h1 | h1
      · have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h1
        rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero, zero_mul, sub_zero]
        exact mul_le_mul_of_nonneg_left this.2 h2
      · have h2 : (a : ℝ) ≤ 0 := by exact_mod_cast h1
        have h3 : (((-a).toNat : ℕ) : ℝ) = -(a : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
        have := mul_le_mul_of_nonpos_left this.1 h2
        rw [h3]
        linarith
  · rw [ite_eq_right hF] at h ⊢
    exact splitTerms_ge P a cs F U ts h

/-- The error of an accepted row is at most its charge. -/
theorem rowTerms_charge (P : Noisy (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t))
    {r : Row} {ts : List Term} (h : rowTerms L r = some ts) :
    -(((rowCost L r : ℕ) : ℝ) * P.loss) ≤ tsum (keyVal P) ts := by
  have hl := P.loss_nonneg
  cases r with
  | qord k x y W U W' U' =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    subst h
    have h1 := P.Q_mono x y (W := toSet W) (W' := toSet W') (U := rel U) (U' := rel U')
      (fun i hi => by rw [mem_toSet] at hi ⊢; exact mem_of_and hc.1.1 hi)
      (fun a b hab => by rw [mem_toSet]; exact (pm_rows W a b).1 (rel_sub hc.2 hab))
      (fun a b hab => rel_sub hc.1.2 hab)
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
    simp only [tsum_cons, tsum_nil, keyVal, rowCost]
    push_cast
    linarith
  | qsum a W U cs =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    simp only [Option.some.injEq] at hx
    subst hx
    have hsrc : ∀ x y, rel U x y → x ∈ toSet W := fun a b hab => by
      rw [mem_toSet]; exact (pm_rows W a b).1 (rel_sub hc hab)
    have e1 := P.prefix_identity (L := rel L) (U := rel U) hL (toSet W) hsrc
    rw [P.sum_out] at e1
    have e3 := residualTerms_ge P hL hy
    rw [rel_on] at e3
    rw [tsum_append, tsum_append, rateTerms_val,
      tsum_grid (keyVal P) (fun x y => mem W x && !mem W y && pm L x y) (fun x y => .q x y W U)
        (fun _ _ => a)]
    have e2 : ∑ x, ∑ y, (if (mem W x && !mem W y && pm L x y) = true then
        (a : ℝ) * keyVal P (.q x y W U) else 0) =
        (a : ℝ) * ∑ x, ∑ y, if x ∈ toSet W ∧ y ∉ toSet W then P.Q x y (toSet W) (rel U) else 0 := by
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', mem_toSet, Bool.not_eq_true, keyVal]
      by_cases h1 : mem W x = true ∧ mem W y = false
      · by_cases h2 : pm L x y = true
        · simp [h1, h2]
        · have hz : P.Q x y (toSet W) (rel U) = 0 := by
            refine sum_eq_zero fun t _ => ?_
            rw [if_neg]
            rintro ⟨rfl, rfl⟩
            exact h2 (hL t)
          simp [h1, h2, hz]
      · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]
    rw [e2]
    set X := ∑ x, ∑ y, if x ∈ toSet W ∧ y ∉ toSet W then P.Q x y (toSet W) (rel U) else 0
    simp only [rowCost]
    push_cast at e3 ⊢
    rcases le_total 0 a with h1 | h1
    · have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h1
      have h3 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
      have := mul_le_mul_of_nonneg_left e1.1 h2
      rw [h3]
      linarith
    · have h2 : (a : ℝ) ≤ 0 := by exact_mod_cast h1
      have := mul_le_mul_of_nonpos_left e1.2 h2
      rw [Int.toNat_of_nonpos h1, Nat.cast_zero, zero_add]
      linarith
  | budget k x y W U W' U' =>
    simp only [rowTerms, Option.some.injEq] at h
    subst h
    have h1 := P.Q_le_C x y (toSet W) (rel U)
    have h2 := P.Q_le_C y x (toSet W') (rel U')
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α := ℝ) k)
    simp only [tsum_cons, tsum_nil, keyVal, rowCost]
    push_cast
    linarith
  | sub k F U F' U' c1 c2 c3 c4 =>
    simp only [rowTerms] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    obtain ⟨x1, x2, h1, h2, rfl⟩ := app3_some hx
    obtain ⟨x3, x4, h3, h4, rfl⟩ := app3_some hy
    simp only [tsum_append]
    have e1 := residualTerms_ge P hL h1
    have e2 := residualTerms_ge P hL h2
    have e3 := residualTerms_ge P hL h3
    have e4 := residualTerms_ge P hL h4
    rw [rel_or, rel_or] at e1
    rw [rel_and, rel_and] at e2
    have := mul_le_mul_of_nonneg_left (P.G_super (rel F) (rel F') (rel U) (rel U'))
      (Nat.cast_nonneg (α := ℝ) k)
    simp only [rowCost]
    push_cast at e1 e2 e3 e4 ⊢
    linarith
  | mon k F U F' U' c1 c2 =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    rw [tsum_append]
    have e1 := residualTerms_ge P hL hx
    have e2 := residualTerms_ge P hL hy
    have := mul_le_mul_of_nonneg_left (P.G_mono (F := rel F) (F' := rel F') (U := rel U) (U' := rel U')
      (fun _ _ h => rel_sub hc.1 h) (fun _ _ h => rel_sub hc.2 h)) (Nat.cast_nonneg (α := ℝ) k)
    simp only [rowCost]
    push_cast at e1 e2 ⊢
    linarith

theorem allTerms_charge (P : Noisy (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t)) :
    ∀ (rs : List Row) (ts : List Term), allTerms L rs = some ts →
      -(((allCost L rs : ℕ) : ℝ) * P.loss) ≤ tsum (keyVal P) ts
  | [], ts, h => by
    simp only [allTerms, Option.some.injEq] at h
    subst h
    simp [allCost]
  | r :: rs, ts, h => by
    simp only [allTerms] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    have h1 := rowTerms_charge P hL hx
    have h2 := allTerms_charge P hL rs y hy
    have e : allCost L (r :: rs) = rowCost L r + allCost L rs := rfl
    rw [tsum_append, e]
    push_cast
    linarith

end Values
end Lossy

open Lossy in
/-- **General certificates**, with the charge. -/
theorem checkGeneral_charge {D : Table} {c : GenCert} (h : checkGeneral D c = true) :
    PriceLoss (dist D) (((allCost (pairMask (isPrim D)) c.rows : ℕ) : ℝ) / c.scale) := by
  unfold checkGeneral at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmet, hscale⟩, hperm⟩, h⟩ := h
  obtain ⟨hd, hpos⟩ := isMetric_sound hmet
  split at h
  · exact absurd h (by simp)
  rename_i ts hts
  split at h
  · exact absurd h (by simp)
  rename_i tot htot
  have hsc : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  set K : ℝ := ((allCost (pairMask (isPrim D)) c.rows : ℕ) : ℝ)
  refine priceLoss_of_reduced hd hpos ?_
  intro I τ _ _ _ P hL hM
  set all := slackTerms D (pairMask (isPrim D)) (pairMask (isMax D)) c.scale ++ ts with hall
  set slots := (plan c.perms all).slots with hslots
  -- the averaged coordinates are constant on orbits
  have hinv : ∀ p ∈ c.perms, ∀ k, Lossy.avg D P (relabel p.fn k) = Lossy.avg D P k := by
    intro p hp k
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hp
    obtain ⟨ρ, h1, h2⟩ := perm_of_isIso hpos hd.self (Array.all_eq_true.1 hperm i hi)
    rw [← Lossy.avg_relabel P h1 k]
    congr 2
    funext i
    exact (h2 i).symm
  obtain ⟨hs, hv⟩ := addTerms_sound (v := Lossy.avg D P) hinv all _ _ tot (by simp) htot
  have h0 : val (Array.replicate slots.size (0 : Int)) (fun i => Lossy.avg D P (slots.getD i default))
      (Array.replicate slots.size (0 : Int)).size = 0 := by
    unfold val
    refine sum_eq_zero fun i hi => ?_
    have hi : i < slots.size := by simpa using hi
    simp [Array.getD, hi]
  have hnn : ∀ k, 0 ≤ Lossy.avg D P k := fun k => sum_nonneg fun σ _ => Lossy.keyVal_nonneg _ k
  have hle : tsum (Lossy.avg D P) all ≤ 0 := by
    rw [h0, zero_add] at hv
    rw [← hv]
    unfold val
    refine sum_nonpos fun i hi => ?_
    have hi := mem_range.1 hi
    have := of_decide_eq_true (Array.all_eq_true.1 h i hi)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hnn _)
    simp only [Array.getD, hi, dif_pos]
    exact_mod_cast this
  have hswap := Lossy.tsum_avg D P all
  have hterm : ∀ σ ∈ isoms D, (c.scale : ℝ) * (∑ i, dist D (P.src i) (P.dst i) * P.rate i -
      ∑ t, dist D (P.tail t) (P.head t) * P.cost t) - K * P.loss ≤ tsum (Lossy.keyVal (P.map σ.symm)) all := by
    intro σ hσ
    have hσ' : ∀ i j, dist D (σ.symm i) (σ.symm j) = dist D i j := fun i j => by
      have := mem_isoms.1 hσ (σ.symm i) (σ.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this.symm
    have hL' : ∀ t, Primitive (dist D) ((P.map σ.symm).tail t) ((P.map σ.symm).head t) :=
      fun t => primitive_iso hσ' (hL t)
    have hM' : ∀ i, (P.map σ.symm).src i = (P.map σ.symm).dst i ∨
        Maximal' (dist D) ((P.map σ.symm).src i) ((P.map σ.symm).dst i) := fun i => by
      rcases hM i with h | h
      · exact Or.inl (congrArg σ.symm h)
      · exact Or.inr (maximal_iso hσ' h)
    have h1 := allTerms_charge (P.map σ.symm) (L := pairMask (isPrim D))
      (fun t => (pm_pairMask _ _ _).2 (isPrim_of (hL' t))) c.rows ts hts
    have h2 := Lossy.slackTerms_val hd (P.map σ.symm) hL' hM' c.scale
    rw [hall, tsum_append, h2]
    have e1 : ∑ i, dist D ((P.map σ.symm).src i) ((P.map σ.symm).dst i) * (P.map σ.symm).rate i =
        ∑ i, dist D (P.src i) (P.dst i) * P.rate i :=
      sum_congr rfl fun i _ => congrArg (· * P.rate i) (hσ' _ _)
    have e2 : ∑ t, dist D ((P.map σ.symm).tail t) ((P.map σ.symm).head t) * (P.map σ.symm).cost t =
        ∑ t, dist D (P.tail t) (P.head t) * P.cost t :=
      sum_congr rfl fun i _ => congrArg (· * P.cost i) (hσ' _ _)
    rw [e1, e2]
    have e3 : (P.map σ.symm).loss = P.loss := rfl
    rw [e3] at h1
    linarith
  have h3 := sum_le_sum hterm
  rw [← hswap, sum_const, nsmul_eq_mul] at h3
  have hcard : (0 : ℝ) < (isoms D).card := by
    have : (1 : Equiv.Perm (Fin 9)) ∈ isoms D := mem_isoms.2 fun i j => rfl
    exact_mod_cast card_pos.2 ⟨_, this⟩
  unfold Noisy.PriceIneq
  by_contra hn
  push Not at hn
  have h5 := mul_lt_mul_of_pos_left hn hsc
  have e5 : (c.scale : ℝ) * (∑ t, dist D (P.tail t) (P.head t) * P.cost t + K / c.scale * P.loss) =
      c.scale * ∑ t, dist D (P.tail t) (P.head t) * P.cost t + K * P.loss := by
    field_simp
  rw [e5] at h5
  have h4 := mul_pos hcard (sub_pos.2 h5)
  linarith

end Checker
end NineSites

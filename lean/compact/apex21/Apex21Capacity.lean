import Apex21Protocol

namespace Apex21

namespace Cut

/-- Vertex K' has two incident edges and originates sessions 4 and 5. -/
theorem boundary : ∀ e : E, ((edge e).1 = 0 ∨ (edge e).2 = 0) → e = 0 ∨ e = 1 := by
  decide

theorem sources : ∀ k : K, (dem k).1 = 0 ↔ k = 4 ∨ k = 5 := by decide
theorem sinks : ∀ k : K, (dem k).2 ≠ 0 := by decide

abbrev Stream (n : Nat) := Fin n → Word

variable {n r : Nat}

def vary (a : Stream n) : Message n :=
  fun k i => if k = 4 then (a i).1 else if k = 5 then (a i).2 else false

theorem outside (x y : Stream n) (v : V) (hv : v ≠ 0) : Own v (vary x) (vary y) := by
  intro k hk
  have h : ¬ (k = 4 ∨ k = 5) := fun h => hv (hk.symm.trans ((sources k).mpr h))
  funext i
  simp [vary, (not_or.mp h).1, (not_or.mp h).2]

def transcript (p : Protocol n r) (a : Stream n) : Stream r :=
  fun t => (p.send (vary a) t 0, p.send (vary a) t 1)

theorem transcriptInjective (p : Protocol n r) (x y : Stream n)
    (h : transcript p x = transcript p y) : x = y := by
  have all : ∀ m : Nat, ∀ t : Fin r, t.val = m →
      ∀ e, p.send (vary x) t e = p.send (vary y) t e := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t ht e
      by_cases hs : sender p.dir t e = 0
      · have hb : (edge e).1 = 0 ∨ (edge e).2 = 0 := by
          unfold sender at hs
          split at hs
          · exact .inl hs
          · exact .inr hs
        rcases boundary e hb with he | he
        · subst e
          exact congrArg Prod.fst (congrFun h t)
        · subst e
          exact congrArg Prod.snd (congrFun h t)
      · apply p.causal _ _ _ _ (outside x y _ hs)
        intro s f hst _
        exact ih s.val (ht ▸ hst) s rfl f
  have messages (k : K) : vary x k = vary y k :=
    p.decodes _ _ _ (outside x y _ (sinks k)) (fun t f _ => all t.val t rfl f)
  funext i
  exact Prod.ext (congrFun (messages 4) i) (congrFun (messages 5) i)

/-- Delete the image of zero and compress the remaining target indices. -/
theorem pigeonhole (a b : Nat) (f : Fin a → Fin b)
    (hf : ∀ i j, f i = f j → i = j) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (f 0)
    | succ b =>
      have ne (i : Fin a) : (f i.succ).val ≠ (f 0).val :=
        fun h => Fin.succ_ne_zero i (hf _ _ (Fin.ext h))
      let g (i : Fin a) : Fin b :=
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
         by have := ne i; split <;> omega⟩
      apply Nat.succ_le_succ (ih b g ?_)
      intro i j hij
      have h := congrArg Fin.val hij
      have hi := ne i
      have hj := ne j
      apply Fin.succ_inj.mp
      apply hf
      apply Fin.ext
      dsimp [g] at h
      split at h <;> split at h <;> omega

def digit (w : Word) : Fin 4 :=
  ⟨w.1.toNat + 2 * w.2.toNat, by rcases w with ⟨a,b⟩; cases a <;> cases b <;> decide⟩

def pair (i : Fin 4) : Word := (i.val % 2 == 1, i.val / 2 == 1)

theorem digitPair : ∀ i, digit (pair i) = i := by decide
theorem pairDigit : ∀ w, pair (digit w) = w := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> decide

def pack : (m : Nat) → Stream m → Fin (4 ^ m)
  | 0, _ => ⟨0, by decide⟩
  | m+1, x =>
    ⟨(digit (x 0)).val + 4 * (pack m (fun i => x i.succ)).val, by
      rw [Nat.pow_succ]
      have := (pack m (fun i => x i.succ)).isLt
      have := (digit (x 0)).isLt
      omega⟩

def unpack : (m : Nat) → Fin (4 ^ m) → Stream m
  | 0, _ => Fin.elim0
  | m+1, q =>
    Fin.cases (pair ⟨q.val % 4, by omega⟩)
      (unpack m ⟨q.val / 4, by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
        exact Nat.lt_of_lt_of_eq q.isLt (Nat.pow_succ 4 m)⟩)

theorem packUnpack (m : Nat) (q : Fin (4 ^ m)) : pack m (unpack m q) = q := by
  induction m with
  | zero =>
    apply Fin.ext
    simp only [pack]
    have : q.val < 1 := q.isLt
    omega
  | succ m ih =>
    apply Fin.ext
    simp only [unpack, pack, Fin.cases_zero, Fin.cases_succ, digitPair, ih]
    omega

theorem packInjective (m : Nat) (x y : Stream m) (h : pack m x = pack m y) : x = y := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    have hv := congrArg Fin.val h
    simp only [pack] at hv
    have hx := (digit (x 0)).isLt
    have hy := (digit (y 0)).isLt
    have he : digit (x 0) = digit (y 0) := by apply Fin.ext; omega
    have ht : (fun i : Fin m => x i.succ) = (fun i : Fin m => y i.succ) := by
      apply ih
      apply Fin.ext
      omega
    funext i
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
    · rw [hi, ← pairDigit (x 0), ← pairDigit (y 0), he]
    · rw [hi]
      exact congrFun ht j

theorem onto (f : Stream n → Stream n) (hf : ∀ x y, f x = f y → x = y) (x : Stream n) :
    ∃ y, f y = x := by
  by_cases witness : ∃ i ∈ List.finRange (4 ^ n), pack n (f (unpack n i)) = pack n x
  · obtain ⟨i, _, hi⟩ := witness
    exact ⟨unpack n i, packInjective n _ _ hi⟩
  · have mem (i : Fin (4 ^ n)) : i ∈ List.finRange (4 ^ n) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i.val, by simp, ?_⟩
      rw [List.getElem_finRange]
      exact Fin.ext rfl
    let g : Fin (4 ^ n + 1) → Fin (4 ^ n) :=
      Fin.cases (pack n x) (fun i => pack n (f (unpack n i)))
    apply False.elim
    apply Nat.not_succ_le_self (4 ^ n)
    apply pigeonhole _ _ g
    intro i j h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
      simp only [g, Fin.cases_zero, Fin.cases_succ] at h
    · rfl
    · exact (witness ⟨j, mem j, h.symm⟩).elim
    · exact (witness ⟨i, mem i, h⟩).elim
    · have he := hf _ _ (packInjective n _ _ h)
      apply Fin.succ_inj.mpr
      rw [← packUnpack n i, ← packUnpack n j, he]

end Cut

/-- Zero-error coding has symmetric rate at most one for every fixed
    direction schedule, including nonlinear protocols with feedback. -/
theorem cutUpper {n r : Nat} (p : Protocol n r) : n ≤ r := by
  apply Nat.le_of_not_lt
  intro hlt
  apply Nat.not_le_of_gt (Nat.pow_lt_pow_of_lt (a := 4) (by decide) hlt)
  apply Cut.pigeonhole _ _ (fun q => Cut.pack r (Cut.transcript p (Cut.unpack n q)))
  intro i j h
  have he := Cut.transcriptInjective p _ _ (Cut.packInjective r _ _ h)
  rw [← Cut.packUnpack n i, ← Cut.packUnpack n j, he]

/-- Every independent assignment in the first opening is attained exactly once. -/
theorem reopening (x : Payload) : ∃ y, firstPayload y = x ∧ ∀ z, firstPayload z = x → z = y := by
  obtain ⟨y, hy⟩ := Cut.onto firstPayload firstInjective x
  exact ⟨y, hy, fun z hz => firstInjective z y (hz.trans hy.symm)⟩

end Apex21

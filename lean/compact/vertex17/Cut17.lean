import Code17

namespace Seventeen

/-- A finite alphabet with at least two letters. -/
structure Alphabet (A : Type) (q : Nat) where
  size : 1 < q
  rank : A → Fin q
  letter : Fin q → A
  rank_letter : ∀ i, rank (letter i) = i
  letter_rank : ∀ x, letter (rank x) = x

namespace Counting

private theorem pigeonhole {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have avoid (i : Fin n) : (f i.succ).val ≠ (f 0).val :=
        fun h => Fin.succ_ne_zero i (inj _ _ (Fin.ext h))
      let g : Fin n → Fin m := fun i =>
        ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
          by have := avoid i; split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j h
      have he := congrArg Fin.val h
      have hi := avoid i
      have hj := avoid j
      apply Fin.succ_inj.mp
      apply inj
      apply Fin.ext
      simp only [g] at he
      split at he <;> split at he <;> omega

variable {q : Nat}

private def prepend {n : Nat} (x : Fin q) (z : Fin (q ^ n)) : Fin (q ^ (n + 1)) :=
  ⟨x.val + q * z.val, by
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt z.isLt)
    rw [Nat.mul_succ, Nat.mul_comm q (q ^ n)] at h
    rw [Nat.pow_succ]
    omega⟩

private def pack : (n : Nat) → (Fin n → Fin q) → Fin (q ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n+1, x => prepend (x 0) (pack n (fun i => x i.succ))

private def unpack (positive : 0 < q) : (n : Nat) → Fin (q ^ n) → Fin n → Fin q
  | 0, _ => fun i => Fin.elim0 i
  | n+1, z =>
    let r : Fin q := ⟨z.val % q, Nat.mod_lt _ positive⟩
    let d : Fin (q ^ n) := ⟨z.val / q, by
      apply (Nat.div_lt_iff_lt_mul positive).mpr
      rw [← Nat.pow_succ]
      exact z.isLt⟩
    Fin.cases r (unpack positive n d)

private theorem pack_unpack (positive : 0 < q) (n : Nat) (z : Fin (q ^ n)) :
    pack n (unpack positive n z) = z := by
  induction n with
  | zero =>
    apply Fin.ext
    have h : z.val < 1 := z.isLt
    change 0 = z.val
    omega
  | succ n ih =>
    apply Fin.ext
    simp only [pack, prepend, unpack, Fin.cases_zero, Fin.cases_succ, ih]
    exact Nat.mod_add_div _ _

private theorem pack_injective (positive : 0 < q) (n : Nat)
    (x y : Fin n → Fin q) (h : pack n x = pack n y) : x = y := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have he := congrArg Fin.val h
    simp only [pack, prepend] at he
    have ha := congrArg (fun z => z % q) he
    have hb := congrArg (fun z => z / q) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
      Nat.mod_eq_of_lt (y 0).isLt] at ha
    simp only [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt (x 0).isLt,
      Nat.div_eq_of_lt (y 0).isLt, Nat.zero_add] at hb
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext ha
    | succ i =>
      exact congrFun (ih (fun j => x j.succ) (fun j => y j.succ) (Fin.ext hb)) i

theorem length_bound {A : Type} {n m : Nat} (a : Alphabet A q)
    (f : (Fin n → A) → (Fin m → A)) (inj : ∀ x y, f x = f y → x = y) :
    n ≤ m := by
  have pos := Nat.zero_lt_of_lt a.size
  let word (z : Fin (q ^ n)) := fun i => a.letter (unpack pos n z i)
  let mapWord (z : Fin (q ^ n)) := pack m (fun j => a.rank (f (word z) j))
  apply (Nat.pow_le_pow_iff_right a.size).mp
  apply pigeonhole mapWord
  intro i j h
  have hc := pack_injective pos m (fun l => a.rank (f (word i) l))
      (fun l => a.rank (f (word j) l)) h
  have hw : word i = word j := by
    apply inj
    funext k
    have ht := congrArg a.letter (congrFun hc k)
    simpa only [a.letter_rank] using ht
  have hu : unpack pos n i = unpack pos n j := by
    funext k
    have ht := congrArg a.rank (congrFun hw k)
    simpa only [word, a.rank_letter] using ht
  have := congrArg (pack n) hu
  simpa only [pack_unpack] using this

end Counting

namespace Cut

variable {A : Type} {n t q : Nat}

/-- Site 0 is the source of three independent sessions. Its three incident
lanes must determine all three messages with the other inputs fixed. -/
def request (i : Bit) : Session := (#[0,3,4] : Array Session)[i.val]'i.isLt

def incident (i : Bit) : Lane := ⟨i.val, by omega⟩

private theorem all_senders : ∀ (w : Lane) (b : Bool),
    (if b then head w else tail w) = 0 → ∃ i, incident i = w := by
  have checked : ∀ (w : Lane) (b : Bool),
      (if b then head w else tail w) = 0 → w.val < 3 := by decide
  intro w b h
  exact ⟨⟨w.val, checked w b h⟩, rfl⟩

private theorem terminals : ∀ k, (demand k).2 ≠ 0 := by decide

def vary (z : A) (x : Fin (3*n) → A) : Messages A n :=
  fun k j =>
    if k = 0 then x (Pipeline.index j 0)
    else if k = 3 then x (Pipeline.index j 1)
    else if k = 4 then x (Pipeline.index j 2)
    else z

theorem varied (z : A) (x : Fin (3*n) → A) (i : Bit) (j : Fin n) :
    vary z x (request i) j = x (Pipeline.index j i) := by
  have cases3 : ∀ b : Bit, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> rfl

theorem fixed (z : A) (x y : Fin (3*n) → A) (k : Session)
    (h : (demand k).1 ≠ 0) : vary z x k = vary z y k := by
  have h₀ : k ≠ 0 := by intro e; subst k; exact h rfl
  have h₃ : k ≠ 3 := by intro e; subst k; exact h rfl
  have h₄ : k ≠ 4 := by intro e; subst k; exact h rfl
  funext j
  simp only [vary, if_neg h₀, if_neg h₃, if_neg h₄]

def record (c : Code A n t) (x : Messages A n) (j : Fin (3*t)) : A :=
  c.send x (incident ⟨j.val % 3, by omega⟩) ⟨j.val / 3, by omega⟩

theorem record_at (c : Code A n t) (x : Messages A n) (j : Fin t) (i : Bit) :
    record c x (Pipeline.index j i) = c.send x (incident i) j := by
  unfold record
  have hi : (⟨(Pipeline.index j i).val % 3, by omega⟩ : Bit) = i := by
    apply Fin.ext
    simp only [Pipeline.index]
    omega
  have hj : (⟨(Pipeline.index j i).val / 3, by omega⟩ : Fin t) = j := by
    apply Fin.ext
    simp only [Pipeline.index]
    omega
  rw [hi, hj]

theorem propagate (c : Code A n t) (x y : Messages A n)
    (outside : ∀ k, (demand k).1 ≠ 0 → x k = y k)
    (same : record c x = record c y) : ∀ j w, c.send x w j = c.send y w j := by
  suffices step : ∀ r, ∀ j : Fin t, j.val = r → ∀ w, c.send x w j = c.send y w j from
    fun j => step j.val j rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro j hj w
    by_cases hs : sender c.directions w j = 0
    · obtain ⟨i,rfl⟩ := all_senders w (c.directions w j) hs
      have he := congrFun same (Pipeline.index j i)
      rwa [record_at, record_at] at he
    · apply c.causal
      constructor
      · intro k hk
        exact outside k (fun h => hs (hk.symm.trans h))
      · intro u l _ hl
        exact ih l.val (by omega) l rfl u

theorem upper (c : Code A n t) (a : Alphabet A q) : n ≤ t := by
  let z := a.letter ⟨0, Nat.zero_lt_of_lt a.size⟩
  let f (x : Fin (3*n) → A) := record c (vary z x)
  have inj (x y : Fin (3*n) → A) (h : f x = f y) : x = y := by
    have he := propagate c (vary z x) (vary z y) (fixed z x y) h
    have hd (k : Session) : vary z x k = vary z y k := by
      apply c.decode
      constructor
      · intro k' hk'
        exact fixed z x y k' (fun hs => terminals k (hk'.symm.trans hs))
      · intro w j _ _
        exact he j w
    funext u
    obtain ⟨j,i,rfl⟩ := Pipeline.all_indices u
    rw [← varied z x i j, ← varied z y i j, hd]
  have := Counting.length_bound a f inj
  omega

def binary : Alphabet Bool 2 where
  size := by decide
  rank := fun b => if b then 1 else 0
  letter := fun i => i == 1
  rank_letter := by decide
  letter_rank := by decide

theorem binary_upper (c : Code Bool n t) : n ≤ t := upper c binary

end Cut
end Seventeen

#print axioms Seventeen.Cut.upper
#print axioms Seventeen.Cut.binary_upper

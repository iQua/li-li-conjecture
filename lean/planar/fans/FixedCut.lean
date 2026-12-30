import FixedCode
import FrameSlots

namespace ThreeFans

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

def binaryAlphabet : Alphabet Bool 2 where
  size := by decide
  rank := fun b => if b then 1 else 0
  letter := fun i => i == 1
  rank_letter := by decide
  letter_rank := by decide

namespace FixedCode

variable {A : Type} {G : Network} {bits : Nat → Nat} {t q : Nat}

/-- The width of each crossing session, including both directions. -/
def cutVolumes (G : Network) (inside : Nat → Bool) (bits : Nat → Nat) : List Nat :=
  G.ids.map fun i =>
    if inside (G.demand i).src = inside (G.demand i).dst then 0 else bits i

/-- Crossing capacity is shared across both directions of an edge. -/
def cutWidths (G : Network) (inside : Nat → Bool) : List Nat :=
  G.links.map fun e => if inside e.u == inside e.v then 0 else e.cap

private def locate : List Nat → Nat → Nat × Nat
  | [], _ => (0,0)
  | w::ws, k =>
    if k < w then (0,k)
    else
      let p := locate ws (k-w)
      (p.1+1, p.2)

private theorem locate_pos (ws : List Nat) (i j : Nat) (hj : j < ws.getD i 0) :
    locate ws (Blocks.pos ws i j) = (i,j) := by
  induction ws generalizing i with
  | nil => simp at hj
  | cons w ws ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero] at hj
      simp [Blocks.pos, locate, hj]
    | succ i =>
      rw [List.getD_cons_succ] at hj
      have eq : Blocks.pos (w::ws) (i+1) j = w + Blocks.pos ws i j := by
        simp [Blocks.pos, Nat.add_assoc]
      rw [eq, locate, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, ih i hj]

/-- One transcript coordinate for each crossing capacity slot and round. -/
def record (c : FixedCode A G bits t) (inside : Nat → Bool) (x : Words A)
    (k : Fin ((cutWidths G inside).sum * t)) : A :=
  let p := locate (cutWidths G inside) (k.val / t)
  c.send x (G.links.getD p.1 default) (k.val % t) p.2

private theorem record_agree (c : FixedCode A G bits t) (inside : Nat → Bool)
    (x y : Words A) (same : c.record inside x = c.record inside y)
    (e : Edge) (he : e ∈ G.links) (hc : inside e.u ≠ inside e.v)
    (r : Nat) (hr : r < t) (j : Nat) (hj : j < e.cap) :
    c.send x e r j = c.send y e r j := by
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  have read : G.links.getD i default = e := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hie]
  have slot : j < (cutWidths G inside).getD i 0 := by
    unfold cutWidths
    rw [Blocks.width G.links _ hi default, read]
    simpa only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ite_false] using hj
  let s := Blocks.pos (cutWidths G inside) i j
  have hs : s < (cutWidths G inside).sum := Blocks.bound slot
  let k : Fin ((cutWidths G inside).sum * t) := ⟨r + t * s, by
    rw [Nat.add_comm, Nat.mul_comm t s]
    exact Blocks.earlier (s := 0) hs hr⟩
  have hd : k.val / t = s := by
    change (r + t * s) / t = s
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : k.val % t = r := by
    change (r + t * s) % t = r
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have loc : locate (cutWidths G inside) s = (i,j) := locate_pos _ _ _ slot
  have h := congrFun same k
  simpa only [record, hd, hm, loc, read] using h

private theorem crossing_edge {e : Edge} {s d : Nat} (inside : Nat → Bool)
    (inc : port s d = edgeKey e) (diff : inside s ≠ inside d) :
    inside e.u ≠ inside e.v := by
  unfold edgeKey port at inc
  have h₁ := congrArg Prod.fst inc
  have h₂ := congrArg Prod.snd inc
  simp only at h₁ h₂
  have cases : (s = e.u ∧ d = e.v) ∨ (s = e.v ∧ d = e.u) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact diff
  · exact Ne.symm diff

private def row (inside : Nat → Bool) (x y : Words A) (v : Nat) : Words A :=
  if inside v then x else y

/-- The mixed input takes one row on each side of the cut. -/
private def mixed (G : Network) (inside : Nat → Bool) (x y : Words A) : Words A :=
  fun i => row inside x y (G.demand i).src i

private theorem mixed_own (G : Network) (inside : Nat → Bool) (x y : Words A) (v : Nat) :
    Own G bits (mixed G inside x y) (row inside x y v) v := by
  intro i _ hi j _
  unfold mixed
  rw [hi]

private theorem between (c : FixedCode A G bits t) (inside : Nat → Bool)
    (x y : Words A) (same : c.record inside x = c.record inside y)
    (e : Edge) (he : e ∈ G.links) (r : Nat) (hr : r < t) (j : Nat) (hj : j < e.cap) :
    c.send (row inside x y (c.sender e r j)) e r j =
    c.send (row inside x y (c.receiver e r j)) e r j := by
  by_cases eq : inside (c.sender e r j) = inside (c.receiver e r j)
  · simp only [row, eq]
  have cross := crossing_edge inside (c.incident e he r hr j hj) eq
  have h := record_agree c inside x y same e he cross r hr j hj
  unfold row
  split <;> split <;> first | rfl | exact h | exact h.symm

/-- If the cut transcripts coincide, each side of the mixed input has the
same observations as in the row from which it takes its source symbols. -/
private theorem rectangle (c : FixedCode A G bits t) (inside : Nat → Bool)
    (x y : Words A) (same : c.record inside x = c.record inside y) :
    ∀ stop, stop ≤ t → ∀ v,
      Seen G c.receiver c.send (mixed G inside x y) (row inside x y v) v stop := by
  intro stop
  induction stop using Nat.strongRecOn with
  | ind stop ih =>
    intro hstop v e he r hr j hj hv
    subst v
    have rt := Nat.lt_of_lt_of_le hr hstop
    exact (c.causal e he r rt j hj _ _ (mixed_own G inside x y _)
      (ih r hr (Nat.le_of_lt rt) _)).trans (between c inside x y same e he r rt j hj)

private theorem opposite (b d : Bool) (h : b ≠ d) (x y : Words A) (i j : Nat)
    (eq : (if b then x else y) i j = (if d then x else y) i j) : x i j = y i j := by
  cases b <;> cases d
  · exact False.elim (h rfl)
  · exact eq.symm
  · exact eq
  · exact False.elim (h rfl)

/-- Equal cut transcripts force equality of every crossing word, even
when the inputs of sessions staying on one side also change. -/
theorem determines (c : FixedCode A G bits t) (inside : Nat → Bool)
    (x y : Words A) (same : c.record inside x = c.record inside y)
    (i : Nat) (hi : i < G.inputs)
    (cross : inside (G.demand i).src ≠ inside (G.demand i).dst)
    (j : Nat) (hj : j < bits i) : x i j = y i j := by
  apply opposite _ _ cross
  exact c.decode i hi _ _ (mixed_own G inside x y _)
    (rectangle c inside x y same t (Nat.le_refl t) _) j hj

private def fill (G : Network) (inside : Nat → Bool) (bits : Nat → Nat)
    (z : A) (x : Fin (cutVolumes G inside bits).sum → A) : Words A :=
  fun i j =>
    if h : j < (cutVolumes G inside bits).getD i 0 then
      x ⟨Blocks.pos (cutVolumes G inside bits) i j, Blocks.bound h⟩
    else z

private theorem source_coordinate (G : Network) (inside : Nat → Bool)
    (bits : Nat → Nat) (i j : Nat) (hi : i < (cutVolumes G inside bits).length)
    (hj : j < (cutVolumes G inside bits).getD i 0) :
    i < G.inputs ∧ inside (G.demand i).src ≠ inside (G.demand i).dst ∧ j < bits i := by
  unfold cutVolumes at hi hj
  rw [List.length_map] at hi
  rw [Blocks.width G.ids _ hi 0] at hj
  have input : i < G.inputs := by simpa only [Network.ids, List.length_range] using hi
  have entry : G.ids.getD i 0 = i := by
    rw [Network.ids, List.getD_eq_getElem?_getD, List.getElem?_range input, Option.getD_some]
  rw [entry] at hj
  split at hj
  · omega
  · exact ⟨input, by assumption, hj⟩

/-- For any fixed schedule the total demand across the cut in both
directions is at most the number of available transmission slots. -/
theorem cut_bound (c : FixedCode A G bits t) (a : Alphabet A q) (inside : Nat → Bool) :
    (cutVolumes G inside bits).sum ≤ (cutWidths G inside).sum * t := by
  let z := a.letter ⟨0, Nat.zero_lt_of_lt a.size⟩
  let inputs := fill G inside bits z
  apply Counting.length_bound a (fun x => c.record inside (inputs x))
  intro x y same
  funext k
  obtain ⟨i, j, hi, hj, hp⟩ := Blocks.cover (cutVolumes G inside bits) k.val k.isLt
  obtain ⟨valid, cross, limited⟩ := source_coordinate G inside bits i j hi hj
  have eq := c.determines inside (inputs x) (inputs y) same i valid cross j limited
  have index : (⟨Blocks.pos (cutVolumes G inside bits) i j, Blocks.bound hj⟩ :
      Fin (cutVolumes G inside bits).sum) = k := Fin.ext hp
  simpa only [inputs, fill, dite_eq_left hj, index] using eq

end FixedCode
end ThreeFans

#print axioms ThreeFans.FixedCode.cut_bound

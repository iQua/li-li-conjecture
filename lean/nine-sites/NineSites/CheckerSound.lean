import NineSites.Checker
import NineSites.Reduce
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-! # Soundness of the signed cut checker -/
namespace NineSites
open Finset
namespace Checker

theorem all9_iff (p : Fin 9 → Bool) : all9 p = true ↔ ∀ i, p i = true := by
  constructor
  · intro h i
    simp only [all9, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    fin_cases i <;> assumption
  · intro h
    simp [all9, h]

/-- The distance encoded by a table. -/
def dist (D : Table) (i j : Fin 9) : ℝ := (D.at i j : ℝ)

theorem isMetric_sound {D : Table} (h : isMetric D = true) :
    Semimetric (dist D) ∧ ∀ x y, x ≠ y → 0 < dist D x y := by
  simp only [isMetric, all9_iff, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at h
  refine ⟨⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩, fun x y hxy => ?_⟩
  · simp [dist, (h x).1]
  · simp [dist, ((h x).2 y).1.1]
  · have := ((h x).2 y).2 z
    unfold dist
    exact_mod_cast this
  · have := (((h x).2 y).1.2).resolve_left hxy
    unfold dist
    exact_mod_cast this

theorem isPrim_of {D : Table} {x y : Fin 9} (h : Primitive (dist D) x y) : isPrim D x y = true := by
  simp only [isPrim, all9_iff, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨h.1, fun k => ?_⟩
  by_cases h1 : k = x
  · exact Or.inl (Or.inl h1)
  by_cases h2 : k = y
  · exact Or.inl (Or.inr h2)
  have := h.2 k h1 h2
  unfold dist at this
  exact Or.inr (by exact_mod_cast this)

theorem isMax_of {D : Table} {x y : Fin 9} (h : Maximal' (dist D) x y) : isMax D x y = true := by
  simp only [isMax, all9_iff, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨h.1, fun k => ?_⟩
  by_cases h1 : k = x
  · exact Or.inl (Or.inl h1)
  by_cases h2 : k = y
  · exact Or.inl (Or.inr h2)
  have := h.2 k h1 h2
  unfold dist at this
  exact Or.inr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- The side described by a mask. -/
def toSet (S : Nat) : Finset (Fin 9) := univ.filter fun i => mem S i = true

@[simp] theorem mem_toSet {S : Nat} {i : Fin 9} : i ∈ toSet S ↔ mem S i = true := by
  simp [toSet]

theorem cuts2_iff (S : Nat) (x y : Fin 9) : cuts2 S x y = true ↔ sep (toSet S) x y := by
  simp only [cuts2, sep, mem_toSet, bne_iff_ne, ne_eq]
  cases mem S x <;> cases mem S y <;> simp

theorem mem_compl_mask (S : Nat) (i : Fin 9) : mem (511 ^^^ S) i = !mem S i := by
  have h : Nat.testBit 511 i.val = true := by fin_cases i <;> rfl
  simp [mem, Nat.testBit_xor, h]

theorem toSet_orient (S : Nat) (x : Fin 9) : toSet (orient S x) = side (toSet S) x := by
  unfold orient side
  simp only [mem_toSet]
  split_ifs
  · rfl
  · ext i
    simp [mem_compl_mask]

theorem mem_of_and {a b : Nat} (h : (a &&& b == a) = true) {i : Fin 9} (ha : mem a i = true) :
    mem b i = true := by
  have h := beq_iff_eq.1 h
  unfold mem at *
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at ha
  exact ha.2

theorem mem_or9 (b : Fin 9 → Nat) (i : Fin 9) :
    mem (b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7 ||| b 8) i = true ↔
      ∃ v, mem (b v) i = true := by
  simp only [mem, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩]
  · rintro ⟨v, h⟩
    fin_cases v <;> simp_all

theorem mem_opp {N : Fin 9 → Nat} {S : Nat} {v i : Fin 9} (hv : mem S v = true)
    (hi : mem (N v) i = true) : mem (opp N S) i = true := by
  unfold opp
  exact (mem_or9 (fun y => if mem S y then N y else 0) i).2 ⟨v, by simpa [hv] using hi⟩

theorem mem_nbr {D : Table} {x y : Fin 9} (h : isMax D x y = true) : mem (nbr D x) y = true := by
  unfold nbr
  refine (mem_or9 (fun y => if isMax D x y then 1 <<< y.val else 0) y).2 ⟨y, ?_⟩
  simp [h, mem, Nat.testBit_shiftLeft]

/-- A function on states read on the nodes of the checker. -/
def onNode (f : State (Fin 9) → ℝ) (a : Node) : ℝ := f (toSet a.side, a.plus)

theorem le_sound {Dm : Fin 9 → Fin 9 → Prop} {N : Fin 9 → Nat}
    (hN : ∀ v i, Dm v i → mem (N v) i = true) {a b : Node} (ha : a.opp = opp N a.side)
    (h : a.le b = true) : StateLE Dm (toSet a.side, a.plus) (toSet b.side, b.plus) := by
  simp only [Node.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun i hi => ?_, fun hp hq v hv i hi => ?_⟩
  · rw [mem_toSet] at hi ⊢
    exact mem_of_and h.1 hi
  · simp only at hp hq
    rw [mem_toSet] at hv ⊢
    refine mem_of_and (h.2.resolve_left ?_) (by rw [ha]; exact mem_opp hv (hN v i hi))
    simp [hp, hq]

/-! ### Transports -/

/-- The pairing of a vector of masses with a function on its indices. -/
def val (w : Array Int) (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, ((w.getD i 0 : Int) : ℝ) * g i

theorem getD_modify (w : Array Int) (f : Int → Int) (i k : ℕ) (hi : i < w.size) :
    (w.modify i f).getD k 0 = if k = i then f (w.getD k 0) else w.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hk : k < w.size
  · have hk' : k < (w.modify i f).size := by simpa using hk
    rw [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk', Array.getElem_modify]
    by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hk' : ¬ k < (w.modify i f).size := by simpa using hk
    have hne : k ≠ i := by omega
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    simp [hne]

theorem val_modify (w : Array Int) (g : ℕ → ℝ) (i : ℕ) (a : Int) (f : Int → Int)
    (hf : ∀ z, f z = z + a) (hi : i < w.size) :
    val (w.modify i f) g w.size = val w g w.size + (a : ℝ) * g i := by
  unfold val
  have : ∀ k ∈ range w.size, (((w.modify i f).getD k 0 : Int) : ℝ) * g k =
      ((w.getD k 0 : Int) : ℝ) * g k + if k = i then (a : ℝ) * g i else 0 := by
    intro k _
    rw [getD_modify w f i k hi]
    split_ifs with h
    · subst h; rw [hf]; push_cast; ring
    · ring
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (range w.size) i, if_pos (mem_range.2 hi)]

theorem runFlow_sound (node : Array Node) (g : ℕ → ℝ)
    (hg : ∀ i j, i < node.size → j < node.size →
      (node.getD i default).le (node.getD j default) = true → g i ≤ g j) :
    ∀ (fl : List (ℕ × ℕ × ℕ)) (w w' : Array Int), w.size = node.size →
      runFlow node fl w = some w' → w'.size = node.size ∧ val w g w.size ≤ val w' g w'.size
  | [], w, w', hs, h => by
    simp only [runFlow, Option.some.injEq] at h
    subst h
    exact ⟨hs, le_rfl⟩
  | (i, j, a) :: rest, w, w', hs, h => by
    simp only [runFlow] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hi, hj⟩, hl⟩ := hc
    have hs1 : (w.modify i (· - (a : Int))).size = w.size := by simp
    have hs2 : ((w.modify i (· - (a : Int))).modify j (· + (a : Int))).size = w.size := by simp
    obtain ⟨r1, r2⟩ := runFlow_sound node g hg rest _ w' (by rw [hs2, hs]) h
    refine ⟨r1, le_trans ?_ r2⟩
    have e1 := val_modify w g i (-(a : Int)) (· - (a : Int)) (fun z => by ring) (by omega)
    have e2 := val_modify (w.modify i (· - (a : Int))) g j (a : Int) (· + (a : Int))
      (fun z => rfl) (by omega)
    rw [hs2]
    rw [hs1] at e2
    rw [e2, e1]
    have h0 := mul_le_mul_of_nonneg_left (hg i j hi hj hl) (Nat.cast_nonneg (α := ℝ) a)
    push_cast
    linarith

theorem sum_range_getD {α : Type} (l : List α) (d : α) (F : α → ℝ) :
    ∑ i ∈ range l.length, F (l.getD i d) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

theorem posList_bound (B : ℝ) : ∀ (l : List Int) (g : ℕ → ℝ),
    (∀ i, i < l.length → 0 ≤ g i ∧ g i ≤ B) →
    ∑ i ∈ range l.length, ((l.getD i 0 : Int) : ℝ) * g i ≤
      ((l.foldr (fun a acc => if 0 < a then a + acc else acc) 0 : Int) : ℝ) * B
  | [], g, _ => by simp
  | a :: l, g, h => by
    have ih := posList_bound B l (fun i => g (i + 1)) (fun i hi => h (i + 1) (by simpa using hi))
    have h0 := h 0 (by simp)
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.foldr_cons]
    split_ifs with ha
    · have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h0.2 this.le]
    · have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 ha
      nlinarith [mul_nonneg_of_nonpos_of_nonpos this (neg_nonpos.2 h0.1)]

theorem val_le_posSum (w : Array Int) (g : ℕ → ℝ) (B : ℝ)
    (h : ∀ i, i < w.size → 0 ≤ g i ∧ g i ≤ B) : val w g w.size ≤ (posSum w : ℝ) * B := by
  have := posList_bound B w.toList g (by simpa using h)
  unfold val posSum
  refine le_trans (le_of_eq ?_) this
  rw [Array.length_toList]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem mem_states {N : Fin 9 → Nat} {x y : Fin 9} : ∀ {cuts : List (Nat × Int)} {p : Node × Int},
    p ∈ states N cuts x y →
      p.1.opp = opp N p.1.side ∧ x ∈ toSet p.1.side ∧ y ∉ toSet p.1.side
  | [], p, h => by simp [states] at h
  | c :: cuts, p, h => by
    have ih := @mem_states N x y cuts p
    simp only [states, List.foldr_cons] at h ih
    split_ifs at h with hc
    · have hs := (cuts2_iff c.1 x y).1 hc
      have hx : x ∈ toSet (orient c.1 x) := by
        rw [toSet_orient]; unfold side; split_ifs with hx <;> simp_all
      have hy : y ∉ toSet (orient c.1 x) := by
        rw [toSet_orient]
        unfold side
        unfold sep at hs
        split_ifs with hx
        · tauto
        · simp only [mem_compl]; tauto
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨rfl, hx, hy⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨rfl, hx, hy⟩
      · exact ih h
    · exact ih h

theorem states_sum (N : Fin 9 → Nat) (x y : Fin 9) (f : State (Fin 9) → ℝ) :
    ∀ cuts : List (Nat × Int),
      ((states N cuts x y).map fun p => ((p.2 : Int) : ℝ) * onNode f p.1).sum =
      (cuts.map fun c => if sep (toSet c.1) x y then
        ((c.2 : Int) : ℝ) * (f (side (toSet c.1) x, true) - f (side (toSet c.1) x, false)) else 0).sum
  | [] => by simp [states]
  | c :: cuts => by
    have ih := states_sum N x y f cuts
    simp only [states, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hc : cuts2 c.1 x y = true
    · rw [if_pos hc, if_pos ((cuts2_iff _ _ _).1 hc)]
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [onNode, toSet_orient]
      push_cast
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((cuts2_iff _ _ _).2 h)), ih, zero_add]

theorem sum_fin_get {α : Type} (l : List α) (F : α → ℝ) :
    ∑ k : Fin l.length, F (l.get k) = (l.map F).sum := by
  rw [← List.sum_ofFn]
  congr 1
  rw [← List.ofFn_get l, List.map_ofFn]
  simp [Function.comp_def]

/-- The sides and weights of a certificate. -/
def cutSet (l : List (Nat × Int)) (k : Fin l.length) : Finset (Fin 9) := toSet (l.get k).1
def cutWt (l : List (Nat × Int)) (k : Fin l.length) : ℝ := (((l.get k).2 : Int) : ℝ)

theorem payOne_sound {flow : Flow} {Dm : Fin 9 → Fin 9 → Prop} {N : Fin 9 → Nat}
    (hN : ∀ v i, Dm v i → mem (N v) i = true) {cuts : List (Nat × Int)} {b : Nat} {x y : Fin 9}
    (h : payOne flow N cuts b x y = true) : Pays Dm (cutSet cuts) (cutWt cuts) b x y := by
  intro B f hB hf hm
  unfold payOne at h
  set st := states N cuts x y with hst
  set node := (st.map (·.1)).toArray with hnode
  set w := (st.map (·.2)).toArray with hw
  simp only at h
  split at h
  · exact absurd h (by simp)
  rename_i w' hr
  have h := of_decide_eq_true h
  have hsize : node.size = st.length := by simp [hnode]
  have hwsize : w.size = st.length := by simp [hw]
  let g : ℕ → ℝ := fun i => onNode f (node.getD i default)
  have hget : ∀ i, i < node.size → ∃ p ∈ st, node.getD i default = p.1 := by
    intro i hi
    have hi' : i < st.length := by omega
    refine ⟨st[i], List.getElem_mem hi', ?_⟩
    simp [hnode, Array.getD, hi']
  have hg : ∀ i j, i < node.size → j < node.size →
      (node.getD i default).le (node.getD j default) = true → g i ≤ g j := by
    intro i j hi hj hl
    obtain ⟨p, hp, ep⟩ := hget i hi
    obtain ⟨q, hq, eq⟩ := hget j hj
    simp only [g]
    rw [ep, eq] at hl ⊢
    have mp := mem_states hp
    have mq := mem_states hq
    exact hm _ _ mp.2.1 mq.2.2 (le_sound hN mp.1 hl)
  obtain ⟨hs', hv⟩ := runFlow_sound node g hg _ w w' (by rw [hwsize, hsize]) hr
  have hb : ∀ i, i < w'.size → 0 ≤ g i ∧ g i ≤ B := by
    intro i hi
    obtain ⟨p, hp, ep⟩ := hget i (by omega)
    simp only [g]
    rw [ep]
    have mp := mem_states hp
    exact hf _ mp.2.1 mp.2.2
  have h1 : val w g w.size = ∑ k, (if sep (cutSet cuts k) x y then cutWt cuts k *
      (f (side (cutSet cuts k) x, true) - f (side (cutSet cuts k) x, false)) else 0) := by
    have e := sum_fin_get cuts (fun c => if sep (toSet c.1) x y then
      ((c.2 : Int) : ℝ) * (f (side (toSet c.1) x, true) - f (side (toSet c.1) x, false)) else 0)
    unfold cutSet cutWt
    rw [e, ← states_sum N x y f cuts, ← hst,
      ← sum_range_getD st (default, 0) (fun p => ((p.2 : Int) : ℝ) * onNode f p.1)]
    unfold val
    rw [hwsize]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    simp [g, hw, hnode, Array.getD, hi, List.getD_eq_getElem?_getD]
  rw [← h1]
  refine hv.trans ((val_le_posSum w' g B hb).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast h

/-- The upper-set test for one direction implies it for the other. -/
theorem _root_.NineSites.Pays.swap {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ]
    {D : V → V → Prop} (hD : ∀ a b, D a b → D b a) {S : κ → Finset V} {lam : κ → ℝ} {c : ℝ}
    {x y : V} (h : Pays D S lam c x y) : Pays D S lam c y x := by
  intro B f hB hf hm
  have := h B (fun s => B - f (s.1ᶜ, !s.2)) hB ?_ ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) this
    by_cases hs : sep (S k) x y
    · have hs' : sep (S k) y x := fun h => hs h.symm
      have e : (side (S k) x)ᶜ = side (S k) y := by
        unfold side
        unfold sep at hs
        by_cases h1 : x ∈ S k <;> by_cases h2 : y ∈ S k <;> simp_all
      rw [if_pos hs, if_pos hs']
      simp only [e, Bool.not_true, Bool.not_false]
      ring
    · have hs' : ¬ sep (S k) y x := fun h => hs fun h' => h h'.symm
      rw [if_neg hs, if_neg hs']
  · intro s hx hy
    have := hf (s.1ᶜ, !s.2) (by simpa using hy) (by simpa using hx)
    constructor <;> linarith [this.1, this.2]
  · intro s u hx hy hsu
    have := hm (u.1ᶜ, !u.2) (s.1ᶜ, !s.2) (by simpa using hy) (by simpa using hx) ⟨?_, ?_⟩
    · linarith
    · exact compl_subset_compl.2 hsu.1
    · intro h1 h2 a ha b hab
      simp only [Bool.not_eq_true', Bool.not_eq_false'] at h1 h2
      simp only [mem_compl] at ha ⊢
      exact fun hb => ha (hsu.2 h2 h1 b hb a (hD _ _ hab))

theorem maximal_symm {V : Type} {d : V → V → ℝ} (hd : Semimetric d) {x y : V}
    (h : Maximal' d x y) : Maximal' d y x :=
  ⟨h.1.symm, fun k h1 h2 => by
    rw [hd.symm y x]
    exact ⟨(h.2 k h2 h1).2, (h.2 k h2 h1).1⟩⟩

theorem primitive_symm {V : Type} {d : V → V → ℝ} (hd : Semimetric d) {x y : V}
    (h : Primitive d x y) : Primitive d y x :=
  ⟨h.1.symm, fun k h1 h2 => by
    have := h.2 k h2 h1
    rw [hd.symm y x, hd.symm y k, hd.symm k x]
    linarith⟩

theorem cover_cast (s t : Fin 9) : ∀ cuts : List (Nat × Int), ((cover cuts s t : Int) : ℝ) =
    (cuts.map fun c => if sep (toSet c.1) s t then ((c.2 : Int) : ℝ) else 0).sum
  | [] => by simp [cover]
  | c :: cuts => by
    have ih := cover_cast s t cuts
    simp only [cover, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    by_cases hc : cuts2 c.1 s t = true
    · rw [if_pos hc, if_pos ((cuts2_iff _ _ _).1 hc)]; push_cast; ring
    · rw [if_neg hc, if_neg (fun h => hc ((cuts2_iff _ _ _).2 h)), zero_add]

/-- **Soundness.** A table accepted by the checker satisfies the price inequality for every
zero-error protocol on nine sites. -/
theorem check_sound {flow : Flow} {D : Table} {c : Cert} (h : checkWith flow D c = true) : PriceOK (dist D) := by
  unfold checkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, all9_iff, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hmet, hscale⟩, hcov⟩, hpay⟩ := h
  obtain ⟨hd, hpos⟩ := isMetric_sound hmet
  refine priceOK_of_signed hd hpos (cutSet c.cuts) (cutWt c.cuts) c.scale
    (by exact_mod_cast hscale) ?_ ?_
  · intro s t hst
    have h1 := (hcov s t).resolve_left (by simp [isMax_of hst])
    have h2 : ((c.scale * D.at s t : ℕ) : ℝ) ≤ ((cover c.cuts s t : Int) : ℝ) := by
      exact_mod_cast h1
    rw [cover_cast, ← sum_fin_get c.cuts (fun c => if sep (toSet c.1) s t then ((c.2 : Int) : ℝ) else 0)] at h2
    push_cast at h2
    exact h2
  · have key : ∀ x y : Fin 9, x < y → Primitive (dist D) x y →
        Pays (Maximal' (dist D)) (cutSet c.cuts) (cutWt c.cuts) (c.scale * dist D x y) x y := by
      intro x y hlt hp
      have h1 : payOne flow (fun x => (#[nbr D 0, nbr D 1, nbr D 2, nbr D 3, nbr D 4, nbr D 5, nbr D 6,
          nbr D 7, nbr D 8] : Array Nat).getD x.val 0) c.cuts (c.scale * D.at x y) x y = true := by
        rcases hpay x y with (h | h) | h
        · simp [isPrim_of hp] at h
        · simp at h; exact absurd hlt (not_lt.2 h)
        · exact h
      have h2 := payOne_sound (Dm := Maximal' (dist D)) (fun v i hvi => by
        have := mem_nbr (isMax_of hvi)
        fin_cases v <;> simpa using this) h1
      simpa [dist] using h2
    intro x y hp
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact key x y h1 hp
    · exact absurd h1 hp.1
    · have := (key y x h1 (primitive_symm hd hp)).swap (fun a b => maximal_symm hd)
      rwa [hd.symm x y]

end Checker
end NineSites

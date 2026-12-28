import SubcubicRouting

/-!
For each path, charge its weight times the distance between its endpoints.
The triangle inequality bounds this by the sum of the hop charges. Summing
over paths gives the routing bound, including for paths that revisit edges.
-/

namespace Subcubic
open SixRouting

namespace Net

theorem key_swap (a b : Nat) : key (b,a) = key (a,b) := by
  simp [key, Nat.min_comm, Nat.max_comm]

theorem price_key (g : Net) (a b : Nat) :
    g.price (key (a,b)) = metric (g.site a) (g.site b) := by
  rcases Nat.le_total a b with h | h
  · simp [price, key, Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [price, key, Nat.min_eq_right h, Nat.max_eq_left h, metric,
      Nat.max_comm, Nat.min_comm]

theorem physical_hop {g : Net} {a b : Nat} (h : g.adjacent a b = true) :
    key (a,b) ∈ g.physical := by
  simp only [adjacent, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with ab | ba
  · exact List.mem_map.mpr ⟨(a,b), (mem_wires ..).mpr ab, rfl⟩
  · exact List.mem_map.mpr ⟨(b,a), (mem_wires ..).mpr ba, key_swap a b⟩

theorem walk_bound {g : Net} (sites : ∀ i < g.size, g.site i < 15)
    {a : Nat} {xs : List Nat} (h : g.walkFrom a xs = true) :
    g.price (ends (a :: xs)) ≤ g.totals (hopsFrom a xs) ∧
    ∀ e ∈ hopsFrom a xs, e ∈ g.physical := by
  induction xs generalizing a with
  | nil => simp [price, ends, metric, totals, hopsFrom]
  | cons b xs ih =>
    simp only [walkFrom, Bool.and_eq_true] at h
    have tail := ih h.2
    constructor
    · have step := h.1
      simp only [adjacent, Bool.and_eq_true, decide_eq_true_eq] at step
      have last : g.site ((b :: xs).getLast?.getD 0) < 15 := by
        have valid {c : Nat} {ys : List Nat} (hc : c < g.size)
            (walk : g.walkFrom c ys = true) :
            (c :: ys).getLast?.getD 0 < g.size := by
          induction ys generalizing c with
          | nil => simpa
          | cons d ys rec =>
            simp only [walkFrom, adjacent, Bool.and_eq_true, decide_eq_true_eq] at walk
            rw [List.getLast?_cons_cons]
            exact rec walk.1.1.2 walk.2
        exact sites _ (valid step.1.2 h.2)
      simp only [price, ends, List.headD_cons, List.getLast?_cons_cons] at tail ⊢
      rw [hopsFrom, totals, List.map_cons, List.sum_cons, price_key]
      exact Nat.le_trans (metric_triangle _ _ _ (sites _ step.1.1) (sites _ step.1.2) last)
        (Nat.add_le_add_left tail.1 _)
    · intro e he
      rw [hopsFrom, List.mem_cons] at he
      rcases he with rfl | he
      · exact physical_hop h.1
      · exact tail.2 _ he

theorem legal_bound {g : Net} (sites : ∀ i < g.size, g.site i < 15)
    {p : List Nat} (h : g.legal p = true) :
    ends p ∈ g.demand ∧ g.price (ends p) ≤ g.totals (hops p) ∧
    ∀ e ∈ hops p, e ∈ g.physical := by
  cases p with
  | nil => simp [legal] at h
  | cons a xs =>
    simp only [legal, Bool.and_eq_true, List.contains_iff] at h
    exact ⟨h.1, walk_bound sites h.2⟩

end Net

variable {W : Type} (L : Amounts W)

/-- For ordered demands this is the delivered amount. For unordered edge keys
it is the sum over all traversals, in either direction, with multiplicity. -/
def bill (xs : List (Entry W)) (e : Link) :=
  L.total xs fun x => if e = x.1 then x.2 else L.z

def value (price : Link → Nat) (xs : List (Entry W)) :=
  L.total xs fun x => L.copies (price x.1) x.2

theorem copy_one (w : W) : L.copies 1 w = w := by
  rw [L.succ 0, show L.copies 0 w = L.z by rfl, L.right]

theorem regroup (price : Link → Nat) (keys : List Link) (xs : List (Entry W)) :
    L.total keys (fun k => L.copies (price k) (bill L xs k)) =
    L.total xs (fun x => L.copies (keys.count x.1) (L.copies (price x.1) x.2)) := by
  simp only [bill, L.copies_total]
  rw [L.swap]
  apply L.total_congr
  intro x _
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    rw [L.cons, ih, List.count_cons]
    by_cases h : k = x.1
    · simp [h, L.succ]
    · simp [h, show ∀ n, L.copies n L.z = L.z from fun n => L.total_empty _, L.left]

theorem sum_append {A : Type} (xs ys : List A) (f : A → W) :
    L.total (xs ++ ys) f = L.add (L.total xs f) (L.total ys f) := by
  induction xs with
  | nil => simp only [List.nil_append, L.nil, L.left]
  | cons x xs ih =>
    simp only [List.cons_append, L.cons, ih]
    have h := L.exchange (f x) (L.total xs f) L.z (L.total ys f)
    rw [L.left, L.right] at h
    exact h.symm

theorem cost_bound {g : Net} (ps : List (Packet W))
    (walks : ∀ p ∈ ps, g.price (ends p.2) ≤ g.totals (hops p.2)) :
    L.le (value L g.price (orders ps)) (value L g.price (uses ps)) := by
  induction ps with
  | nil => exact L.refl _
  | cons p ps ih =>
    simp only [value, orders, uses, List.map_cons, List.flatMap_cons, L.cons,
      sum_append, L.total_map, L.copies_sum]
    apply L.mono
    · exact L.copies_mono (walks p (by simp)) _
    · simpa only [value, orders, uses, L.total_map] using
        ih (fun q h => walks q (List.mem_cons_of_mem _ h))

theorem weigh_le (n : Nat) {x y : W} (h : L.le x y) :
    L.le (L.copies n x) (L.copies n y) :=
  L.total_le _ _ _ fun _ _ => h

namespace Net

/-- With common demand r and shared edge budget b, every fractional routing
satisfies (28 * scale) r ≤ (27 * scale) b. -/
def Upper (g : Net) (scale : Nat) : Prop :=
  ∀ {W : Type} (L : Amounts W) (ps : List (Packet W)) (r b : W),
    (∀ p ∈ ps, g.legal p.2 = true) →
    (∀ d ∈ g.demand, L.le r (bill L (orders ps) d)) →
    (∀ e ∈ g.physical, L.le (bill L (uses ps) e) b) →
    L.le (L.copies (28*scale) r) (L.copies (27*scale) b)

theorem upper {g : Net} {scale : Nat} (h : g.dual scale = true) :
    g.Upper scale := by
  intro W L ps r b legal served capacity
  simp only [dual, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    vertices, List.mem_range, decide_eq_true_eq] at h
  have paths := fun p hp => legal_bound h.1.1.1 (legal p hp)
  have demand :
      L.le (L.copies (28*scale) r) (value L g.price (orders ps)) := by
    rw [← h.1.2, totals, ← L.copies_sum]
    apply L.trans (L.total_le g.demand _ (fun e =>
      L.copies (g.price e) (bill L (orders ps) e))
      (fun e he => weigh_le L _ (served e he)))
    rw [regroup, value]
    apply L.total_le
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    rw [h.1.1.2 _ (paths p hp).1, copy_one]
    exact L.refl _
  have edges :
      L.le (value L g.price (uses ps)) (L.copies (27*scale) b) := by
    rw [← h.2, totals, ← L.copies_sum]
    refine L.trans ?_ (L.total_le g.physical (fun e =>
      L.copies (g.price e) (bill L (uses ps) e)) _
      (fun e he => weigh_le L _ (capacity e he)))
    rw [regroup, value]
    apply L.total_le
    intro x hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    have count : 1 ≤ g.physical.count e :=
      List.count_pos_iff.mpr ((paths p hp).2.2 _ he)
    have step := L.copies_mono count (L.copies (g.price e) p.1)
    rw [copy_one] at step
    exact step
  exact L.trans demand (L.trans (cost_bound L ps (fun p hp => (paths p hp).2.1)) edges)

end Net
end Subcubic

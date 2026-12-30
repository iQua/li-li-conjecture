import Network17

namespace Seventeen.Routing

def price (e : Link) : Nat :=
  (#[2, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2,
    1, 2, 1, 2, 1, 2, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1] : Array Nat)[e.val]'e.isLt

def distance (k : Session) : Nat :=
  (#[6, 6, 7, 6, 6, 6, 5, 5,
    4] : Array Nat)[k.val]'k.isLt

def potential (k : Session) (v : Site) : Nat :=
  let rows : Array (Vector Nat 17) :=
    #[#v[0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4, 5, 4, 6, 5, 5, 6],
      #v[1, 3, 0, 2, 1, 2, 3, 3, 2, 4, 3, 4, 5, 5, 6, 4, 5],
      #v[2, 0, 3, 1, 2, 3, 4, 2, 5, 3, 4, 5, 6, 4, 5, 7, 6],
      #v[0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4, 5, 4, 6, 5, 5, 6],
      #v[0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4, 5, 4, 6, 5, 5, 6],
      #v[2, 0, 3, 1, 2, 3, 4, 2, 5, 3, 4, 5, 6, 4, 5, 7, 6],
      #v[3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 3, 2, 3, 3, 4, 4, 5],
      #v[3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 3, 2, 3, 3, 4, 4, 5],
      #v[2, 4, 3, 3, 2, 1, 0, 2, 1, 1, 2, 3, 2, 4, 3, 3, 4]]
  (rows[k.val]'k.isLt).get v

theorem price_budget :
    ((List.finRange 33).map (fun e => price e * capacity e)).sum = 49 := by decide

theorem demand_budget : ((List.finRange 9).map distance).sum = 51 := by decide

theorem potentials : ∀ (k : Session) (e : Link),
    potential k (edge e).2 ≤ potential k (edge e).1 + price e ∧
    potential k (edge e).1 ≤ potential k (edge e).2 + price e := by
  decide

theorem endpoints : ∀ k, potential k (demand k).1 = 0 ∧
    potential k (demand k).2 = distance k := by decide

/-- The walk may use a link in either direction and may visit it repeatedly. -/
def arrive : Site → List Link → Option Site
  | v, [] => some v
  | v, e :: es =>
    if v = (edge e).1 then arrive (edge e).2 es
    else if v = (edge e).2 then arrive (edge e).1 es
    else none

theorem walk_bound (k : Session) (es : List Link) (a b : Site)
    (valid : arrive a es = some b) :
    potential k b ≤ potential k a + (es.map price).sum := by
  induction es generalizing a with
  | nil =>
    have h : a = b := Option.some.inj valid
    subst b
    simp
  | cons e es ih =>
    simp only [arrive] at valid
    simp only [List.map_cons, List.sum_cons]
    split at valid
    · rename_i h
      rw [h]
      have := ih _ valid
      have := (potentials k e).1
      omega
    · split at valid
      · rename_i h
        rw [h]
        have := ih _ valid
        have := (potentials k e).2
        omega
      · contradiction

structure Shipment (W : Type) where
  k : Session
  mass : W
  path : List Link
  valid : arrive (demand k).1 path = some (demand k).2

variable {W : Type}

theorem shipment_bound (p : Shipment W) : distance p.k ≤ (p.path.map price).sum := by
  simpa only [(endpoints p.k).1, (endpoints p.k).2, Nat.zero_add]
    using walk_bound p.k p.path _ _ p.valid

def hit {n : Nat} (k j : Fin n) : Nat := if j = k then 1 else 0

theorem one_price : ∀ e, ((List.finRange 33).map (fun j => price j * hit e j)).sum =
    price e := by decide

theorem one_distance : ∀ k, ((List.finRange 9).map (fun j => distance j * hit k j)).sum =
    distance k := by decide

theorem add_sum {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

def visits (e : Link) : List Link → Nat
  | [] => 0
  | a :: rest => hit a e + visits e rest

theorem sum_prices (es : List Link) :
    ((List.finRange 33).map (fun j => price j * visits j es)).sum = (es.map price).sum := by
  induction es with
  | nil => decide
  | cons e es ih =>
    simp only [visits, Nat.mul_add, add_sum, one_price, ih, List.map_cons, List.sum_cons]

/-- The four-term identity follows from associativity and commutativity.
`le` is the preorder on amounts, `z` is the empty amount. -/
structure Amounts (W : Type) where
  z : W
  add : W → W → W
  le : W → W → Prop
  left : ∀ x, add z x = x
  right : ∀ x, add x z = x
  exchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  mono : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  bottom : ∀ x, le z x

namespace Amounts

variable {A B : Type} (L : Amounts W)

def total (xs : List A) (f : A → W) : W :=
  (xs.map f).foldr L.add L.z

theorem nil (f : A → W) : L.total [] f = L.z := rfl
theorem cons (a : A) (as : List A) (f : A → W) :
    L.total (a :: as) f = L.add (f a) (L.total as f) := rfl

theorem total_congr (xs : List A) (f g : A → W) (h : ∀ a ∈ xs, f a = g a) :
    L.total xs f = L.total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_le (xs : List A) (f g : A → W) (h : ∀ a ∈ xs, L.le (f a) (g a)) :
    L.le (L.total xs f) (L.total xs g) := by
  induction xs with
  | nil => exact L.refl _
  | cons a xs ih =>
    apply L.mono (h a (by simp))
    exact ih (by intro x hx; exact h x (by simp [hx]))

theorem total_empty (xs : List A) : L.total xs (fun _ => L.z) = L.z := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cons, ih, L.left]

theorem total_add (xs : List A) (f g : A → W) :
    L.total xs (fun x => L.add (f x) (g x)) = L.add (L.total xs f) (L.total xs g) := by
  induction xs with
  | nil => exact (L.left _).symm
  | cons a xs ih => rw [cons, cons, cons, ih, L.exchange]

theorem swap (as : List A) (bs : List B) (f : A → B → W) :
    L.total as (fun a => L.total bs (f a)) =
    L.total bs (fun b => L.total as (fun a => f a b)) := by
  induction as with
  | nil => simp only [nil, total_empty]
  | cons a as ih =>
    simp only [cons, ih]
    exact (L.total_add bs (f a) (fun b => L.total as (fun x => f x b))).symm

def copies (n : Nat) (w : W) := L.total (List.range n) (fun _ => w)

theorem succ (n : Nat) (w : W) : L.copies (n+1) w = L.add w (L.copies n w) := by
  unfold copies total
  simp only [List.map_const', List.length_range, List.replicate_succ, List.foldr_cons]

theorem copies_mono {m n : Nat} (h : m ≤ n) (w : W) : L.le (L.copies m w) (L.copies n w) := by
  induction h with
  | refl => exact L.refl _
  | @step k _ ih =>
    rw [succ]
    apply L.trans ih
    have ha := L.mono (L.bottom w) (L.refl (L.copies k w))
    rwa [L.left] at ha

theorem copies_add (m n : Nat) (w : W) :
    L.copies (m+n) w = L.add (L.copies m w) (L.copies n w) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (L.left _).symm
  | succ m ih =>
    rw [Nat.succ_add, succ, succ, ih]
    have ha := L.exchange w (L.copies m w) L.z (L.copies n w)
    rw [L.left, L.right] at ha
    exact ha.symm

theorem copies_total (n : Nat) (xs : List A) (f : A → W) :
    L.copies n (L.total xs f) = L.total xs (fun a => L.copies n (f a)) :=
  L.swap (List.range n) xs (fun _ => f)

theorem copies_mul (m n : Nat) (w : W) :
    L.copies m (L.copies n w) = L.copies (m*n) w := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [succ, ih, Nat.succ_mul, Nat.add_comm, copies_add]

theorem copies_sum (xs : List A) (f : A → Nat) (w : W) :
    L.total xs (fun a => L.copies (f a) w) = L.copies (xs.map f).sum w := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [cons, ih, List.map_cons, List.sum_cons, copies_add]

def delivered (ps : List (Shipment W)) (k : Session) : W :=
  L.total ps (fun p => if k = p.k then p.mass else L.z)

def load (ps : List (Shipment W)) (e : Link) : W :=
  L.total ps (fun p => L.copies (visits e p.path) p.mass)

theorem demand_sum (ps : List (Shipment W)) :
    L.total (List.finRange 9) (fun k => L.copies (distance k) (L.delivered ps k)) =
    L.total ps (fun p => L.copies (distance p.k) p.mass) := by
  simp only [delivered, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  have h (k : Session) :
      L.copies (distance k) (if k = p.k then p.mass else L.z) =
      L.copies (distance k * hit p.k k) p.mass := by
    by_cases he : k = p.k
    · simp [he, hit]
    · simp [he, hit, copies, total_empty, nil]
  simp only [h, copies_sum, one_distance]

theorem link_sum (ps : List (Shipment W)) :
    L.total (List.finRange 33) (fun e => L.copies (price e) (L.load ps e)) =
    L.total ps (fun p => L.copies (p.path.map price).sum p.mass) := by
  simp only [load, copies_total]
  rw [swap]
  apply L.total_congr
  intro p _
  simp only [copies_mul, copies_sum, sum_prices]

/-- The ordered additive formulation covers fractional weights of arbitrary precision.
Both directions are charged to the same link. -/
theorem fractional_upper (ps : List (Shipment W)) (r u : W)
    (served : ∀ k, L.le r (L.delivered ps k))
    (shared : ∀ e, L.le (L.load ps e) (L.copies (capacity e) u)) :
    L.le (L.copies 51 r) (L.copies 49 u) := by
  have a : L.le (L.copies 51 r) (L.total ps (fun p => L.copies (distance p.k) p.mass)) := by
    rw [← demand_budget, ← copies_sum, ← L.demand_sum ps]
    apply L.total_le
    intro k _
    apply L.total_le
    intro _ _
    exact served k
  have b : L.le (L.total ps (fun p => L.copies (distance p.k) p.mass))
      (L.total ps (fun p => L.copies (p.path.map price).sum p.mass)) := by
    apply L.total_le
    intro p _
    exact L.copies_mono (shipment_bound p) p.mass
  have c : L.le (L.total ps (fun p => L.copies (p.path.map price).sum p.mass))
      (L.copies 49 u) := by
    rw [← L.link_sum ps, ← price_budget, ← copies_sum]
    apply L.total_le
    intro e _
    rw [← copies_mul]
    apply L.total_le
    intro _ _
    exact shared e
  exact L.trans a (L.trans b c)

end Amounts

def natural : Amounts Nat where
  z := 0
  add := Nat.add
  le := Nat.le
  left := Nat.zero_add
  right := Nat.add_zero
  exchange := by
    intro a b c d
    change a+b+(c+d) = a+c+(b+d)
    omega
  refl := Nat.le_refl
  trans := Nat.le_trans
  mono := Nat.add_le_add
  bottom := Nat.zero_le

theorem natural_copies (n m : Nat) : natural.copies n m = n * m := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Amounts.succ, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

def Routable (bits rounds : Nat) : Prop :=
  ∃ ps : List (Shipment Nat), (∀ k, bits ≤ natural.delivered ps k) ∧
    (∀ e, natural.load ps e ≤ capacity e * rounds)

theorem upper {bits rounds : Nat} (h : Routable bits rounds) : 51 * bits ≤ 49 * rounds := by
  obtain ⟨ps, served, shared⟩ := h
  have step := natural.fractional_upper ps bits rounds served (fun e => by
    rw [natural_copies]
    exact shared e)
  rw [natural_copies, natural_copies] at step
  exact step

/-- One unit here means 1/51 of a symbol. The two pairs of coincident
demands have separate flows, each with mass 49. -/
def packing : List (Shipment Nat) := [
  ⟨0, 2, [2, 4, 3, 18], by decide⟩,
  ⟨0, 8, [2, 7, 17, 18], by decide⟩,
  ⟨0, 7, [0, 16, 28, 30], by decide⟩,
  ⟨0, 2, [1, 6, 9, 13, 27], by decide⟩,
  ⟨0, 1, [0, 16, 26, 27], by decide⟩,
  ⟨0, 29, [2, 8, 10, 24, 27], by decide⟩,
  ⟨1, 5, [6, 8, 7, 22], by decide⟩,
  ⟨1, 8, [6, 10, 21, 22], by decide⟩,
  ⟨1, 28, [6, 9, 12, 17, 22], by decide⟩,
  ⟨1, 6, [6, 10, 25, 31], by decide⟩,
  ⟨1, 1, [5, 14, 16, 28], by decide⟩,
  ⟨1, 1, [5, 20, 29, 28], by decide⟩,
  ⟨2, 1, [4, 8, 6, 5, 20], by decide⟩,
  ⟨2, 1, [4, 8, 10, 19, 20], by decide⟩,
  ⟨2, 3, [4, 2, 0, 14, 20], by decide⟩,
  ⟨2, 8, [3, 12, 13, 26, 29], by decide⟩,
  ⟨2, 15, [4, 8, 9, 13, 26, 29], by decide⟩,
  ⟨2, 8, [3, 18, 27, 26, 29], by decide⟩,
  ⟨2, 13, [3, 17, 21, 24, 26, 29], by decide⟩,
  ⟨6, 20, [11, 15, 23], by decide⟩,
  ⟨6, 2, [12, 17, 23], by decide⟩,
  ⟨6, 6, [9, 10, 25], by decide⟩,
  ⟨6, 9, [13, 24, 25], by decide⟩,
  ⟨6, 12, [11, 15, 21, 25], by decide⟩,
  ⟨7, 9, [11, 15, 21, 25], by decide⟩,
  ⟨7, 6, [13, 26, 29, 32], by decide⟩,
  ⟨7, 10, [11, 15, 22, 31], by decide⟩,
  ⟨7, 13, [12, 18, 30, 31], by decide⟩,
  ⟨7, 11, [13, 27, 30, 31], by decide⟩,
  ⟨8, 2, [14, 19, 25], by decide⟩,
  ⟨8, 45, [14, 20, 32], by decide⟩,
  ⟨8, 2, [16, 28, 31], by decide⟩,
  ⟨3, 1, [1, 6, 10, 25], by decide⟩,
  ⟨3, 48, [1, 5, 19, 25], by decide⟩,
  ⟨4, 9, [2, 7, 21, 25], by decide⟩,
  ⟨4, 40, [0, 16, 28, 31], by decide⟩,
  ⟨5, 29, [4, 7, 23], by decide⟩,
  ⟨5, 20, [3, 18, 30, 31], by decide⟩]

theorem packing_delivered : ∀ k, natural.delivered packing k = 49 := by decide

theorem packing_load : ∀ e, natural.load packing e = capacity e * 51 := by decide

theorem attained : Routable 49 51 :=
  ⟨packing, fun k => Nat.le_of_eq (packing_delivered k).symm,
    fun e => Nat.le_of_eq (packing_load e)⟩

namespace Amounts
variable (L : Amounts W)

def scale (u : W) (p : Shipment Nat) : Shipment W :=
  ⟨p.k, L.copies p.mass u, p.path, p.valid⟩

theorem scaled_delivery (u : W) (ps : List (Shipment Nat)) (k : Session) :
    L.delivered (ps.map (L.scale u)) k = L.copies (natural.delivered ps k) u := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change L.add (if k = p.k then L.copies p.mass u else L.z)
        (L.delivered (ps.map (L.scale u)) k) =
        L.copies ((if k = p.k then p.mass else 0) + natural.delivered ps k) u
    rw [ih, copies_add]
    split <;> rfl

theorem scaled_load (u : W) (ps : List (Shipment Nat)) (e : Link) :
    L.load (ps.map (L.scale u)) e = L.copies (natural.load ps e) u := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change L.add (L.copies (visits e p.path) (L.copies p.mass u))
        (L.load (ps.map (L.scale u)) e) =
        L.copies (natural.copies (visits e p.path) p.mass + natural.load ps e) u
    rw [ih, natural_copies, copies_mul, copies_add]

theorem fractional_attained (u : W) :
    ∃ ps : List (Shipment W), (∀ k, L.delivered ps k = L.copies 49 u) ∧
      (∀ e, L.load ps e = L.copies (capacity e) (L.copies 51 u)) := by
  refine ⟨packing.map (L.scale u), ?_, ?_⟩
  · intro k
    rw [scaled_delivery, packing_delivered]
  · intro e
    rw [scaled_load, packing_load, copies_mul]

end Amounts

end Seventeen.Routing

#print axioms Seventeen.Routing.Amounts.fractional_upper
#print axioms Seventeen.Routing.Amounts.fractional_attained
#print axioms Seventeen.Routing.upper
#print axioms Seventeen.Routing.attained

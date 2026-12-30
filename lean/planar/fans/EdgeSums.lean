import Matching

/-!
Exact simultaneous accounting on many edges. Each column of the load
vector occupies a base-2^44 digit. A bound on every digit makes equality
of the two integers equivalent to equality on every edge, without any
hashing or probabilistic check.
-/

namespace ThreeFans.EdgeSums

def radix : Nat := 2^44

def pack : List Edge → (Edge → Nat) → Nat
  | [], _ => 0
  | e :: es, f => f e + radix * pack es f

theorem unpack {es : List Edge} {f g : Edge → Nat}
    (hf : ∀ e ∈ es, f e < radix) (hg : ∀ e ∈ es, g e < radix)
    (eq : pack es f = pack es g) : ∀ e ∈ es, f e = g e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [pack, pack] at eq
    have he := congrArg (· % radix) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf e (by simp)),
      Nat.mod_eq_of_lt (hg e (by simp))] at he
    rw [he] at eq
    have tail := Nat.eq_of_mul_eq_mul_left (show 0 < radix by decide) (Nat.add_left_cancel eq)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact he
    · exact ih (fun x hx => hf x (by simp [hx])) (fun x hx => hg x (by simp [hx])) tail a ha

theorem pack_zero (es : List Edge) : pack es (fun _ => 0) = 0 := by
  induction es <;> simp [pack, *]

theorem plus (es : List Edge) (f g : Edge → Nat) :
    pack es (fun e => f e + g e) = pack es f + pack es g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [pack, pack, pack, ih, Nat.mul_add]
    omega

theorem times (es : List Edge) (f : Edge → Nat) (n : Nat) :
    pack es (fun e => f e * n) = pack es f * n := by
  induction es with
  | nil => simp [pack]
  | cons e es ih =>
    rw [pack, pack, ih, Nat.add_mul, Nat.mul_assoc]

variable {G : Network} {coin : Port → Nat}

def Represents (G : Network) (coin : Port → Nat) : Prop :=
  ∀ k ∈ G.keyList, coin k = pack G.links (fun e => if k = edgeKey e then 1 else 0)

theorem walk (hc : Represents G coin) (ks : List Port) (hw : ∀ k ∈ ks, k ∈ G.keyList) :
    pack G.links (fun e => ks.count (edgeKey e)) = (ks.map coin).sum := by
  induction ks with
  | nil => simp [pack_zero]
  | cons k ks ih =>
    simp only [List.count_cons, beq_iff_eq, List.map_cons, List.sum_cons]
    rw [plus, ih (fun a ha => hw a (by simp [ha])), ← hc k (hw k (by simp)), Nat.add_comm]

def loads (G : Network) (ps : List (Shipment Nat)) (e : Edge) :=
  (ps.map fun p => (p.trace G).count (edgeKey e) * p.mass).sum

def charge (G : Network) (coin : Port → Nat) (p : Shipment Nat) :=
  ((p.trace G).map coin).sum * p.mass

theorem pack_loads (hc : Represents G coin) (ps : List (Shipment Nat))
    (hv : ∀ p ∈ ps, p.valid G = true) :
    pack G.links (loads G ps) = (ps.map (charge G coin)).sum := by
  induction ps with
  | nil => exact pack_zero _
  | cons p ps ih =>
    have hw := hv p (by simp)
    simp only [Shipment.valid, Network.legal, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hw
    change pack G.links (fun e => (p.trace G).count (edgeKey e) * p.mass + loads G ps e) =
      charge G coin p + (ps.map (charge G coin)).sum
    rw [plus, times, walk hc (p.trace G) hw.2, ih (fun a ha => hv a (by simp [ha]))]
    rfl

theorem bounded (ps : List (Shipment Nat)) (w : Nat)
    (hb : ∀ p ∈ ps, (p.trace G).length ≤ 4 ∧ p.mass ≤ w) (e : Edge) :
    loads G ps e ≤ ps.length * (4 * w) := by
  induction ps with
  | nil => simp [loads]
  | cons p ps ih =>
    have b := hb p (by simp)
    have a := Nat.le_trans (List.count_le_length (a := edgeKey e)) b.1
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul a b.2) (ih (fun r hr => hb r (by simp [hr])))

theorem sum_whole {A : Type} (xs : List A) (f : A → Nat) :
    whole.total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Amounts.cons, ih, List.map_cons, List.sum_cons]
    rfl

theorem used (G : Network) (ps : List (Shipment Nat)) (e : Edge) :
    whole.used G ps (edgeKey e) = loads G ps e := by
  simp only [Amounts.used, sum_whole, whole_copies, loads]

end ThreeFans.EdgeSums

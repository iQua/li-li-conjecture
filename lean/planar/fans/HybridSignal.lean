import HybridTiming

/-!
The two indices of a word are the demand label and the bit coordinate.
Each batch has an arbitrary word. The first coordinates are forwarded and
the remaining coordinates are inputs to independent binary circuits.
-/

namespace ThreeFans.Plan
open Blocks

abbrev Word := Nat → Nat → Bool

variable (P : Plan)

def rawIndex (i a : Nat) := pos (P.rawBits (P.row i).k) i a

def codedIndex (i a : Nat) :=
  (P.rawBits (P.owner i)).sum + pos (P.codedBits (P.owner i)) i a

def feed (x : Word) (a i : Nat) := x (P.owner i) (P.codedIndex i a)

def signal (x : Word) : Use → Bool
  | .hop i _ a => x (P.row i).k (P.rawIndex i a)
  | .send j a => value P.circuit (P.feed x a) (P.circuit.inputs + j)

def Local (x y : Word) (v : Nat) : Prop :=
  ∀ i < P.net.inputs, (P.net.demand i).src = v →
    ∀ a < P.delivered i, x i a = y i a

def Prior (x y : Word) (v stage : Nat) : Prop :=
  ∀ u, P.active u → P.receiver u = v → P.stage u < stage → P.signal x u = P.signal y u

theorem raw_bound {i a : Nat} (hi : i < P.routes.length) (ha : a < (P.row i).mass) :
    P.rawIndex i a < P.delivered (P.row i).k := by
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
  apply bound
  rw [rawBits, width _ _ hi ⟨0, [], 0⟩, ite_eq_left]
  · exact ha
  · rfl

variable {P}

theorem coded_bound (r : P.Ready) {j a : Nat} (hj : j < P.circuit.inputs)
    (ha : a < P.copies) : P.codedIndex j a < P.delivered (P.owner j) := by
  have hj' : j < P.owners.length := by rw [r.width]; exact hj
  have hw : a < (P.codedBits (P.owner j)).getD j 0 := by
    rw [codedBits, width _ _ hj' 0, ite_eq_left]
    · exact ha
    · rfl
  have hb := bound hw
  rw [codedBits, count_width] at hb
  exact Nat.add_lt_add_left hb _

/-- Every coordinate of every demand has a designated carrier. -/
theorem coverage (r : P.Ready) (i a : Nat) (ha : a < P.delivered i) :
    (∃ j b, j < P.routes.length ∧ b < (P.row j).mass ∧
      (P.row j).k = i ∧ P.rawIndex j b = a) ∨
    (∃ j b, j < P.circuit.inputs ∧ b < P.copies ∧
      P.owner j = i ∧ P.codedIndex j b = a) := by
  by_cases h : a < (P.rawBits i).sum
  · left
    obtain ⟨j,b,hj,hb,he⟩ := map_cover P.routes
      (fun p => if i = p.k then p.mass else 0) ⟨0, [], 0⟩ h
    change b < (if i = (P.row j).k then (P.row j).mass else 0) at hb
    split at hb
    · next eq =>
      subst i
      exact ⟨j,b,hj,hb,rfl,he⟩
    · omega
  · right
    have ht : a - (P.rawBits i).sum < (P.codedBits i).sum := by
      rw [codedBits, count_width]
      unfold delivered at ha
      omega
    obtain ⟨j,b,hj,hb,he⟩ := map_cover P.owners (fun x => if x = i then P.copies else 0) 0 ht
    change b < (if P.owner j = i then P.copies else 0) at hb
    rw [r.width] at hj
    split at hb
    · next eq =>
      subst i
      refine ⟨j,b,hj,hb,rfl,?_⟩
      unfold codedIndex codedBits
      rw [he]
      omega
    · omega

theorem locations (r : P.Ready) {i : Nat} (hi : i < P.circuit.inputs) :
    P.owner i < P.net.inputs ∧
    (P.net.demand (P.owner i)).src = (atLabel P.circuit.program i).dst ∧
    (P.net.demand (P.owner i)).dst = (atLabel P.circuit.program (P.circuit.outputs+i)).src := by
  have h := of_decide_eq_true (List.all_eq_true.mp r.ends _ (List.mem_range.mpr hi))
  have q := ends P.circuit r.code i hi
  simp only [terminals, decide_eq_true_eq] at q
  exact ⟨h.1, h.2.1.symm.trans q.1, h.2.2.symm.trans q.2.1.symm⟩

theorem xor_congr (f g : Nat → Bool) (is : List Nat)
    (h : ∀ i ∈ is, f i = g i) : sumBits f is = sumBits g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [sumBits, sumBits, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

/-- This applies to both physical sends and the final local XORs. -/
theorem gate_local (r : P.Ready) {a i : Nat} (ha : a < P.copies)
    (hi : P.circuit.inputs ≤ i) (hu : i < P.circuit.size) (x y : Word)
    (hl : P.Local x y (atLabel P.circuit.program i).src)
    (hp : P.Prior x y (atLabel P.circuit.program i).src (atLabel P.circuit.program i).stage) :
    value P.circuit (P.feed x a) i = value P.circuit (P.feed y a) i := by
  rw [value_eq _ r.code _ i hi hu, value_eq _ r.code _ i hi hu]
  apply xor_congr
  intro j hj
  obtain ⟨hh, site, when⟩ := local_and_earlier P.circuit r.code 0 i j hi hu hj
  simp only [timeAt, Nat.zero_add] at when
  by_cases h : j < P.circuit.inputs
  · rw [input_value _ _ _ h, input_value _ _ _ h]
    have atSrc := locations r h
    exact hl _ atSrc.1 (atSrc.2.1.trans site) _ (coded_bound r h ha)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have hk : k < P.circuit.slots := Nat.lt_of_add_lt_add_left hh
    exact hp (.send k a) ⟨hk,ha⟩ site when

theorem forwarding_end (u : Nat) (vs : List Nat) :
    (u :: vs).getD vs.length 0 = Network.lastSite u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons, List.getD_cons_succ, Network.lastSite]
    exact ih v

theorem last_vertex (r : P.Ready) {i : Nat} (hi : i < P.routes.length) :
    P.vertex i (P.row i).tail.length = (P.net.demand (P.row i).k).dst :=
  (forwarding_end _ _).trans (row_ok r hi).2.1

theorem local_send (r : P.Ready) (x y : Word) {u : Use} (hu : P.active u)
    (hl : P.Local x y (P.sender u)) (hp : P.Prior x y (P.sender u) (P.stage u)) :
    P.signal x u = P.signal y u := by
  cases u with
  | hop i j a =>
    obtain ⟨hi,hj,ha⟩ := hu
    cases j with
    | zero => exact hl _ (row_ok r hi).1 rfl _ (P.raw_bound hi ha)
    | succ j =>
      exact hp (.hop i j a) ⟨hi, Nat.lt_of_succ_lt hj, ha⟩ rfl (Nat.lt_succ_self _)
  | send j a =>
    have h : P.circuit.inputs + j < P.circuit.outputs := Nat.add_lt_add_left hu.1 _
    exact gate_local r hu.2 (Nat.le_add_right _ _)
      (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) x y hl hp

end ThreeFans.Plan

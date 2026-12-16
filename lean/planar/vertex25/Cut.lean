import Base

/-!
A zero-error two-sided cut argument. Each side of a cut may collaborate
freely. Fix the inputs internal to either side. A deterministic protocol
then gives a binary conversation tree on the two tuples to be exchanged.
At each node the sender is specified by the public transcript so far.
The sender can use any function of its own tuple. Each leaf permits two
arbitrary local decoders with access to their own inputs.
-/

namespace ThreeFans

inductive Dialog (A B : Type)
  | done (atA : A → B) (atB : B → A)
  | askA (send : A → Bool) (yes no : Dialog A B)
  | askB (send : B → Bool) (yes no : Dialog A B)

namespace Dialog
variable {A B : Type}

def depth : Dialog A B → Nat
  | done _ _ => 0
  | askA _ p q => max p.depth q.depth + 1
  | askB _ p q => max p.depth q.depth + 1

def ok : Dialog A B → A → B → Prop
  | done f g, a, b => f a = b ∧ g b = a
  | askA t p q, a, b => if t a then p.ok a b else q.ok a b
  | askB t p q, a, b => if t b then p.ok a b else q.ok a b

theorem singleton (xs : List A) (nd : xs.Nodup) (a : A)
    (h : ∀ x ∈ xs, a = x) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have eq := (h x (by simp)).symm.trans (h y (by simp))
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

theorem powers (p q : Nat) : 2^p + 2^q ≤ 2^(max p q + 1) := by
  have h₁ : 2^p ≤ 2^max p q := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have h₂ : 2^q ≤ 2^max p q := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

/-- A leaf can be correct throughout a rectangle only if it contains
at most one input pair. Each transmission splits its current rectangle. -/
theorem rectangle (p : Dialog A B) (xs : List A) (ys : List B)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, p.ok x y) :
    xs.length * ys.length ≤ 2^p.depth := by
  induction p generalizing xs ys with
  | done f g =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp
      | cons y ys =>
        have a := singleton (x::xs) hx (g y) (fun t ht => (h t ht y (by simp)).2)
        have b := singleton (y::ys) hy (f x) (fun t ht => (h x (by simp) t ht).1)
        exact Nat.mul_le_mul a b
  | askA t p q ip iq =>
    have l := ip (xs.filter t) ys (List.filter_sublist.nodup hx) hy (by
      intro x hxt y hyt
      obtain ⟨hxs, ht⟩ := List.mem_filter.mp hxt
      simpa [ok, ht] using h x hxs y hyt)
    have r := iq (xs.filter (fun a => !(t a))) ys (List.filter_sublist.nodup hx) hy (by
      intro x hxt y hyt
      obtain ⟨hxs, ht⟩ := List.mem_filter.mp hxt
      simp at ht
      simpa [ok, ht] using h x hxs y hyt)
    have s := (List.filter_append_perm t xs).length_eq
    rw [List.length_append] at s
    rw [depth, ← s, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add l r) (powers _ _)
  | askB t p q ip iq =>
    have l := ip xs (ys.filter t) hx (List.filter_sublist.nodup hy) (by
      intro x hxt y hyt
      obtain ⟨hys, ht⟩ := List.mem_filter.mp hyt
      simpa [ok, ht] using h x hxt y hys)
    have r := iq xs (ys.filter (fun b => !(t b))) hx (List.filter_sublist.nodup hy) (by
      intro x hxt y hyt
      obtain ⟨hys, ht⟩ := List.mem_filter.mp hyt
      simp at ht
      simpa [ok, ht] using h x hxt y hys)
    have s := (List.filter_append_perm t ys).length_eq
    rw [List.length_append] at s
    rw [depth, ← s, Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add l r) (powers _ _)

theorem converse {a b : Nat} (p : Dialog (Fin (2^a)) (Fin (2^b)))
    (h : ∀ x y, p.ok x y) : a+b ≤ p.depth := by
  have r := p.rectangle _ _ (List.nodup_finRange _) (List.nodup_finRange _)
    (fun x _ y _ => h x y)
  rw [List.length_finRange, List.length_finRange, ← Nat.pow_add] at r
  apply Nat.le_of_not_lt
  intro hlt
  exact Nat.not_lt.mpr r (Nat.pow_lt_pow_right (by decide) hlt)

end Dialog

namespace Network
variable (G : Network)

def fromSite (w : Nat) := (G.demands.toList.filter
  (fun d => d.src == w && d.dst != w)).length

def toSite (w : Nat) := (G.demands.toList.filter
  (fun d => d.dst == w && d.src != w)).length

def incident (w : Nat) := (G.links.map fun e =>
  if e.u = w ∨ e.v = w then e.cap else 0).sum

def Tight (w : Nat) : Prop := w < G.sites ∧ 0 < G.incident w ∧
  G.fromSite w + G.toSite w = G.incident w

theorem tight_cut (w : Nat) (hw : G.Tight w) (n t : Nat)
    (p : Dialog (Fin (2^(G.fromSite w * n))) (Fin (2^(G.toSite w * n))))
    (h : ∀ x y, p.ok x y) (budget : p.depth ≤ G.incident w * t) : n ≤ t := by
  have h' := Nat.le_trans (p.converse h) budget
  rw [← Nat.add_mul, hw.2.2] at h'
  exact Nat.le_of_mul_le_mul_left h' hw.2.1

end Network

#print axioms Network.tight_cut

end ThreeFans

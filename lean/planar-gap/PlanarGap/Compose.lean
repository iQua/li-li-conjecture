import PlanarGap.Bounds

/-!
# Combining codes

Codes can be run side by side, repeated, moved to another alphabet, and combined with paths.
The result is `mix`: a code together with a fractional routing of the remaining traffic gives
codes whose rates approach the rate of the combination.
-/

open Finset

namespace PlanarGap

variable {V E J : Type} {N : Net V E} {S : Sess V J}

namespace Code

/-- The code is linear: every transmitted symbol is a linear function of the messages. -/
def IsLinear {F : Type} [Field F] {v : J → ℕ} (P : Code N S F v) : Prop :=
  ∀ i, ∃ L : (Sym v → F) →ₗ[F] F, ∀ x, P.val i x = L x

/-- Run two codes side by side. -/
def par {A : Type} {v v' : J → ℕ} (P : Code N S A v) (Q : Code N S A v') :
    Code N S A (fun j => v j + v' j) where
  ι := P.ι ⊕ Q.ι
  fin := inferInstance
  edge := Sum.elim P.edge Q.edge
  tx := Sum.elim P.tx Q.tx
  rx := Sum.elim P.rx Q.rx
  joins := by rintro (i | i) <;> [exact P.joins i; exact Q.joins i]
  time := Sum.elim P.time Q.time
  val := Sum.elim (fun i x => P.val i fun m => x ⟨m.1, Fin.castAdd _ m.2⟩)
    (fun i x => Q.val i fun m => x ⟨m.1, Fin.natAdd _ m.2⟩)
  causal := by
    rintro (i | i) x y hx hk
    · exact P.causal i _ _ (fun m hm => hx ⟨m.1, _⟩ hm) (fun k h1 h2 => hk (.inl k) h1 h2)
    · exact Q.causal i _ _ (fun m hm => hx ⟨m.1, _⟩ hm) (fun k h1 h2 => hk (.inr k) h1 h2)
  decode := by
    rintro ⟨j, k⟩ x y hx hk
    induction k using Fin.addCases with
    | left k =>
      exact P.decode ⟨j, k⟩ (fun m => x ⟨m.1, Fin.castAdd _ m.2⟩) (fun m => y ⟨m.1, Fin.castAdd _ m.2⟩)
        (fun m hm => hx ⟨m.1, _⟩ hm) (fun i h => hk (.inl i) h)
    | right k =>
      exact Q.decode ⟨j, k⟩ (fun m => x ⟨m.1, Fin.natAdd _ m.2⟩) (fun m => y ⟨m.1, Fin.natAdd _ m.2⟩)
        (fun m hm => hx ⟨m.1, _⟩ hm) (fun i h => hk (.inr i) h)

theorem count_par [DecidableEq E] {A : Type} {v v' : J → ℕ} (P : Code N S A v)
    (Q : Code N S A v') (e : E) : (P.par Q).count e = P.count e + Q.count e := by
  classical
  unfold count
  simp only [← Fintype.card_subtype]
  show Fintype.card {i : P.ι ⊕ Q.ι // Sum.elim P.edge Q.edge i = e} = _
  rw [Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum]
  rfl

theorem par_linear {F : Type} [Field F] {v v' : J → ℕ} {P : Code N S F v} {Q : Code N S F v'}
    (hP : P.IsLinear) (hQ : Q.IsLinear) : (P.par Q).IsLinear := by
  rintro (i | i)
  · obtain ⟨L, hL⟩ := hP i
    exact ⟨L.comp (LinearMap.funLeft F F fun m => ⟨m.1, Fin.castAdd _ m.2⟩), fun x => hL _⟩
  · obtain ⟨L, hL⟩ := hQ i
    exact ⟨L.comp (LinearMap.funLeft F F fun m => ⟨m.1, Fin.natAdd _ m.2⟩), fun x => hL _⟩

/-- Run `n` copies of a code over `A` and transport blocks over another alphabet `B`: blocks of
`a` input symbols are embedded into `A^n`, and blocks in `A^n` are sent as `b` symbols. -/
def recode {A B : Type} {v : J → ℕ} (P : Code N S A v) {n a b : ℕ}
    (emb : (Fin a → B) → (Fin n → A)) (hemb : Function.Injective emb)
    (enc : (Fin n → A) → (Fin b → B)) (henc : Function.Injective enc) :
    Code N S B (fun j => v j * a) :=
  let φ : (Sym (fun j => v j * a) → B) → Fin n → Sym v → A :=
    fun x κ m => emb (fun α => x ⟨m.1, finProdFinEquiv (m.2, α)⟩) κ
  { ι := P.ι × Fin b
    fin := inferInstance
    edge := fun i => P.edge i.1
    tx := fun i => P.tx i.1
    rx := fun i => P.rx i.1
    joins := fun i => P.joins i.1
    time := fun i => P.time i.1
    val := fun i x => enc (fun κ => P.val i.1 (φ x κ)) i.2
    causal := by
      rintro ⟨i, β⟩ x y hx hk
      suffices h : (fun κ => P.val i (φ x κ)) = fun κ => P.val i (φ y κ) by
        exact congrFun (congrArg enc h) β
      funext κ
      apply P.causal
      · intro m hm
        have : (fun α => x ⟨m.1, finProdFinEquiv (m.2, α)⟩) =
            fun α => y ⟨m.1, finProdFinEquiv (m.2, α)⟩ := funext fun α => hx ⟨m.1, _⟩ hm
        exact congrFun (congrArg emb this) κ
      · intro k h1 h2
        exact congrFun (henc (a₁ := fun κ => P.val k (φ x κ)) (a₂ := fun κ => P.val k (φ y κ))
          (funext fun β' => hk (k, β') h1 h2)) κ
    decode := by
      rintro ⟨j, l⟩ x y hx hk
      obtain ⟨⟨l1, α⟩, rfl⟩ := finProdFinEquiv.surjective l
      have : emb (fun α => x ⟨j, finProdFinEquiv (l1, α)⟩) =
          emb (fun α => y ⟨j, finProdFinEquiv (l1, α)⟩) := by
        funext κ
        refine P.decode ⟨j, l1⟩ (φ x κ) (φ y κ) ?_ ?_
        · intro m hm
          have : (fun α => x ⟨m.1, finProdFinEquiv (m.2, α)⟩) =
              fun α => y ⟨m.1, finProdFinEquiv (m.2, α)⟩ := funext fun α => hx ⟨m.1, _⟩ hm
          exact congrFun (congrArg emb this) κ
        · intro k h
          exact congrFun (henc (a₁ := fun κ => P.val k (φ x κ)) (a₂ := fun κ => P.val k (φ y κ))
            (funext fun β' => hk (k, β') h)) κ
      exact congrFun (hemb this) α }

theorem count_recode [DecidableEq E] {A B : Type} {v : J → ℕ} (P : Code N S A v) {n a b : ℕ}
    (emb : (Fin a → B) → (Fin n → A)) (hemb : Function.Injective emb)
    (enc : (Fin n → A) → (Fin b → B)) (henc : Function.Injective enc) (e : E) :
    (P.recode emb hemb enc henc).count e = P.count e * b := by
  classical
  unfold count
  show (univ.filter fun i : P.ι × Fin b => P.edge i.1 = e).card = _
  have : (univ.filter fun i : P.ι × Fin b => P.edge i.1 = e) =
      (univ.filter fun i => P.edge i = e) ×ˢ (univ : Finset (Fin b)) := by
    ext ⟨i, β⟩; simp
  rw [this, Finset.card_product]; simp

end Code

/-! ### Pairs of counts that some code attains -/

/-- Some code over an alphabet with `q` symbols uses exactly `u e` transmissions on every edge and
delivers `v j` symbols to every session. -/
def Ach [DecidableEq E] (N : Net V E) (S : Sess V J) (q : ℕ) (u : E → ℕ) (v : J → ℕ) : Prop :=
  ∃ P : Code N S (Fin q) v, ∀ e, P.count e = u e

section
variable [DecidableEq E] {q : ℕ} {u u' : E → ℕ} {v v' : J → ℕ}

theorem Ach.add (h : Ach N S q u v) (h' : Ach N S q u' v') : Ach N S q (u + u') (v + v') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  exact ⟨P.par Q, fun e => by rw [Code.count_par, hP, hQ]; rfl⟩

theorem Ach.zero : Ach N S q (0 : E → ℕ) (0 : J → ℕ) := by
  refine ⟨{ ι := Empty, fin := inferInstance, edge := Empty.elim, tx := Empty.elim,
            rx := Empty.elim, joins := fun i => i.elim, time := Empty.elim,
            val := fun i => i.elim, causal := fun i => i.elim,
            decode := fun m => m.2.elim0 }, fun e => ?_⟩
  simp [Code.count]

theorem Ach.smul (h : Ach N S q u v) (M : ℕ) : Ach N S q (M • u) (M • v) := by
  induction M with
  | zero => simpa using Ach.zero
  | succ M ih => simpa [add_smul] using ih.add h

/-- Change of alphabet. -/
theorem Ach.recode (h : Ach N S q u v) {q' n a b : ℕ} (ha : q' ^ a ≤ q ^ n) (hb : q ^ n ≤ q' ^ b) :
    Ach N S q' (fun e => u e * b) (fun j => v j * a) := by
  obtain ⟨P, hP⟩ := h
  have e1 : Nonempty ((Fin a → Fin q') ↪ (Fin n → Fin q)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  have e2 : Nonempty ((Fin n → Fin q) ↪ (Fin b → Fin q')) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb)
  obtain ⟨f⟩ := e1
  obtain ⟨g⟩ := e2
  exact ⟨P.recode f f.injective g g.injective, fun e => by rw [Code.count_recode, hP]⟩

/-! ### Paths are codes -/

omit [DecidableEq E] in
theorem walk_get : ∀ (p : List (E × V)) (a b : V), N.IsWalk a p b →
    (∀ k (h : k < p.length), N.Joins (p[k]).1 ((verts a p)[k]'(by simp only [verts, List.length_cons, List.length_map]; omega)) (p[k]).2) ∧
    (verts a p)[p.length]'(by simp [verts]) = b
  | [], a, b, h => by
    have : a = b := h
    exact ⟨fun k hk => absurd hk (by simp), by simpa [verts] using this⟩
  | x :: p, a, b, h => by
    obtain ⟨h1, h2⟩ := walk_get p x.2 b h.2
    refine ⟨?_, by simpa [verts] using h2⟩
    intro k hk
    cases k with
    | zero => simpa [verts] using h.1
    | succ k => simpa [verts] using h1 k (by simpa using hk)

theorem card_get_eq_count {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (a : β) :
    (univ.filter fun i : Fin l.length => f l[i] = a).card = (l.map f).count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.count_cons, ← ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, add_comm]
    congr 1
    by_cases h : f b = a <;> simp [h]

/-- A path is a code that forwards one symbol. -/
theorem path_code [DecidableEq J] (A : Type) {j : J} {p : List (E × V)}
    (h : N.IsWalk (S.src j) p (S.dst j)) :
    ∃ P : Code N S A (fun j' => if j = j' then 1 else 0), (∀ e, P.count e = load p e) ∧
      ∀ i, ∃ m, ∀ x, P.val i x = x m := by
  obtain ⟨h1, h2⟩ := walk_get p _ _ h
  let m0 : Sym fun j' => if j = j' then 1 else 0 := ⟨j, ⟨0, by simp⟩⟩
  have uniq : ∀ m : Sym fun j' => if j = j' then 1 else 0, m = m0 := by
    rintro ⟨j', k⟩
    by_cases hj : j = j'
    · subst hj
      have := k.2
      simp only [ite_true] at this
      have hk : k.1 = 0 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
    · exfalso
      have := k.2
      simp [hj] at this
  refine ⟨{ ι := Fin p.length
            fin := inferInstance
            edge := fun k => (p[k]).1
            tx := fun k => (verts (S.src j) p)[k.1]'(by have := k.2; simp only [verts, List.length_cons, List.length_map]; omega)
            rx := fun k => (p[k]).2
            joins := fun k => h1 k.1 k.2
            time := fun k => k.1
            val := fun _ x => x m0
            causal := ?_
            decode := ?_ }, ?_, fun _ => ⟨m0, fun _ => rfl⟩⟩
  · rintro ⟨k, hk⟩ x y hx hr
    cases k with
    | zero => exact hx m0 rfl
    | succ k => exact hr ⟨k, by omega⟩ (by simp [verts]) (by simp)
  · intro m x y hx hr
    rw [uniq m] at *
    by_cases hp : p.length = 0
    · refine hx m0 ?_
      have : p = [] := List.length_eq_zero_iff.mp hp
      subst this
      exact h
    · refine hr ⟨p.length - 1, by omega⟩ ?_
      show (p[p.length - 1]).2 = S.dst j
      rw [← h2]
      have : ∀ n (hn : n = p.length - 1 + 1) (h : n < (verts (S.src j) p).length),
          (verts (S.src j) p)[n] = (p[p.length - 1]'(by omega)).2 := by
        intro n hn h; subst hn; simp [verts]
      exact (this _ (by omega) _).symm
  · intro e
    exact card_get_eq_count Prod.fst p e

theorem Ach.path [DecidableEq J] {j : J} {p : List (E × V)}
    (h : N.IsWalk (S.src j) p (S.dst j)) :
    Ach N S q (load p) (fun j' => if j = j' then 1 else 0) := by
  obtain ⟨P, hP, _⟩ := path_code (Fin q) h
  exact ⟨P, hP⟩

/-- Some linear code over `F` uses exactly `u e` transmissions on every edge and delivers `v j`
symbols to every session. -/
def LinAch (N : Net V E) (S : Sess V J) (F : Type) [Field F] (u : E → ℕ) (v : J → ℕ) : Prop :=
  ∃ P : Code N S F v, P.IsLinear ∧ ∀ e, P.count e = u e

variable {F : Type} [Field F]

theorem LinAch.add (h : LinAch N S F u v) (h' : LinAch N S F u' v') :
    LinAch N S F (u + u') (v + v') := by
  obtain ⟨P, hP, h1⟩ := h
  obtain ⟨Q, hQ, h2⟩ := h'
  exact ⟨P.par Q, Code.par_linear hP hQ, fun e => by rw [Code.count_par, h1, h2]; rfl⟩

theorem LinAch.zero : LinAch N S F (0 : E → ℕ) (0 : J → ℕ) := by
  refine ⟨{ ι := Empty, fin := inferInstance, edge := Empty.elim, tx := Empty.elim,
            rx := Empty.elim, joins := fun i => i.elim, time := Empty.elim,
            val := fun i => i.elim, causal := fun i => i.elim,
            decode := fun m => m.2.elim0 }, fun i => i.elim, fun e => ?_⟩
  simp [Code.count]

theorem LinAch.path [DecidableEq J] {j : J} {p : List (E × V)}
    (h : N.IsWalk (S.src j) p (S.dst j)) :
    LinAch N S F (load p) (fun j' => if j = j' then 1 else 0) := by
  obtain ⟨P, hP, h1⟩ := path_code F h
  refine ⟨P, fun i => ?_, hP⟩
  obtain ⟨m, hm⟩ := h1 i
  exact ⟨LinearMap.proj m, hm⟩

end

end PlanarGap

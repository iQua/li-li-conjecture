import PlanarGap.FanBounds

/-!
# The code for the network with `m` fans

Linear codes of the paper for any number of fans, in four stages:

1. Every sender completes its lists to the sum zero and sends all entries except one to `Z`. The far
   vertices send the symbols `n` to `N` and `v` to `V`.
2. The near vertices send differences to the hub.
3. The hub sends one difference per session.
4. The near vertices forward it to far destinations.
-/

open Finset

namespace PlanarGap

/-! ### Codes from linear functions -/

section
variable {V E J : Type} {N : Net V E} {S : Sess V J} {F : Type} [Field F]

/-- One symbol of every session. -/
abbrev Msg (J F : Type) := Sym (fun _ : J => 1) → F

/-- A linear code with one symbol per session. By linearity, a vertex can compute a symbol if the
symbol vanishes whenever everything that the vertex knows vanishes. -/
def linCode (ι : Type) [Fintype ι] (edge : ι → E) (tx rx : ι → V)
    (joins : ∀ i, N.Joins (edge i) (tx i) (rx i)) (time : ι → ℕ) (sym : ι → Msg J F →ₗ[F] F)
    (causal : ∀ i z, (∀ j, S.src j = tx i → z ⟨j, 0⟩ = 0) →
      (∀ k, rx k = tx i → time k < time i → sym k z = 0) → sym i z = 0)
    (decode : ∀ j z, (∀ j', S.src j' = S.dst j → z ⟨j', 0⟩ = 0) →
      (∀ k, rx k = S.dst j → sym k z = 0) → z ⟨j, 0⟩ = 0) : Code N S F (fun _ => 1) where
  ι := ι
  fin := inferInstance
  edge := edge
  tx := tx
  rx := rx
  joins := joins
  time := time
  val i x := sym i x
  causal i x y hx hk := by
    rw [← sub_eq_zero, ← map_sub]
    refine causal i _ (fun j hj => ?_) (fun k h1 h2 => ?_)
    · rw [Pi.sub_apply, sub_eq_zero]; exact hx ⟨j, 0⟩ hj
    · rw [map_sub, sub_eq_zero]; exact hk k h1 h2
  decode := by
    rintro ⟨j, l⟩ x y hx hk
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    have := decode j (x - y) (fun j' h => ?_) (fun k h => ?_)
    · rwa [Pi.sub_apply, sub_eq_zero] at this
    · rw [Pi.sub_apply, sub_eq_zero]; exact hx ⟨j', 0⟩ h
    · rw [map_sub, sub_eq_zero]; exact hk k h

end

variable {m : ℕ} {F : Type} [Field F]

/-! ### The symbols -/

/-- The symbol of the session `j`. -/
def msg (j : Ses m) : Msg (Ses m) F →ₗ[F] F := LinearMap.proj ⟨j, 0⟩

/-- Entry `j` of the completed list of sender `k` in fan `i`. The entry for the own fan `i` makes the
sum of the list zero. -/
def entry (s : Bool) (k : Fin 3) (i j : Fin m) : Msg (Ses m) F →ₗ[F] F :=
  if h : i ≠ j then msg (.list s k ⟨(i, j), h⟩)
  else -∑ t : {t : Fin m // i ≠ t}, msg (.list s k ⟨(i, t), t.2⟩)

/-- The symbol that `A s` sends to `V`. -/
def symA (s : Bool) (i : Fin m) : Msg (Ses m) F →ₗ[F] F := msg (.x s i) - entry (!s) 1 i i

/-- The symbols that `N s` receives from `A s`, `L s` and `C s`. -/
def symN (s : Bool) (k : Fin 3) (i : Fin m) : Msg (Ses m) F →ₗ[F] F :=
  match k with
  | 0 => symA s i + entry s 0 i i
  | 1 => msg (.vL s i) + entry s 2 i i
  | 2 => msg (.vC s i) + msg (.ret s i)

variable [NeZero m]

/-- The transmissions of the four stages. -/
inductive Tr (m : ℕ) [NeZero m]
  | toZ (s : Bool) (k : Fin 3) (i : Fin m) (j : {j : Fin m // j ≠ 0})
  | toN (s : Bool) (k : Fin 3) (i : Fin m)
  | toV (s : Bool) (c : Bool) (i : Fin m)
  | repZ (s : Bool) (q : {q : Fin 3 × Fin m // q ≠ (0, 0)}) (j : {j : Fin m // j ≠ 0})
  | repN (s : Bool) (c : Bool) (i : Fin m)
  | repV (k : Fin 3) (i : Fin m)
  | corr (j : Ses m)
  | fwdList (s : Bool) (k : Fin 3) (e : Two m)
  | fwdC (s : Bool) (i : Fin m)
  | fwdRet (s : Bool) (i : Fin m)

namespace Tr

/-- Entries of a list except the one with the number 0. -/
abbrev Pos (m : ℕ) [NeZero m] := {j : Fin m // j ≠ 0}

/-- All transmissions, listed by their kinds. -/
abbrev Raw (m : ℕ) [NeZero m] :=
  (Bool × Fin 3 × Fin m × Pos m) ⊕ (Bool × Fin 3 × Fin m) ⊕ (Bool × Bool × Fin m) ⊕
  (Bool × {q : Fin 3 × Fin m // q ≠ (0, 0)} × Pos m) ⊕ (Bool × Bool × Fin m) ⊕ (Fin 3 × Fin m) ⊕
  Ses m ⊕ (Bool × Fin 3 × Two m) ⊕ (Bool × Fin m) ⊕ (Bool × Fin m)

/-- The transmission with a given raw form. -/
def ofRaw : Raw m → Tr m
  | .inl (s, k, i, j) => .toZ s k i j
  | .inr (.inl (s, k, i)) => .toN s k i
  | .inr (.inr (.inl (s, c, i))) => .toV s c i
  | .inr (.inr (.inr (.inl (s, q, j)))) => .repZ s q j
  | .inr (.inr (.inr (.inr (.inl (s, c, i))))) => .repN s c i
  | .inr (.inr (.inr (.inr (.inr (.inl (k, i)))))) => .repV k i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) => .corr j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, k, e)))))))) => .fwdList s k e
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, i))))))))) => .fwdC s i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, i))))))))) => .fwdRet s i

/-- The raw form of a transmission. -/
def toRaw : Tr m → Raw m
  | .toZ s k i j => .inl (s, k, i, j)
  | .toN s k i => .inr (.inl (s, k, i))
  | .toV s c i => .inr (.inr (.inl (s, c, i)))
  | .repZ s q j => .inr (.inr (.inr (.inl (s, q, j))))
  | .repN s c i => .inr (.inr (.inr (.inr (.inl (s, c, i)))))
  | .repV k i => .inr (.inr (.inr (.inr (.inr (.inl (k, i))))))
  | .corr j => .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))
  | .fwdList s k e => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, k, e))))))))
  | .fwdC s i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (s, i)))))))))
  | .fwdRet s i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, i)))))))))

def rawEquiv : Raw m ≃ Tr m where
  toFun := ofRaw
  invFun := toRaw
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

instance : Fintype (Tr m) := Fintype.ofEquiv _ rawEquiv

theorem sum_tr (f : Tr m → ℕ) : ∑ t, f t =
    ∑ s, ∑ k, ∑ i, ∑ j, f (.toZ s k i j) + (∑ s, ∑ k, ∑ i, f (.toN s k i) +
    (∑ s, ∑ c, ∑ i, f (.toV s c i) + (∑ s, ∑ q, ∑ j, f (.repZ s q j) +
    (∑ s, ∑ c, ∑ i, f (.repN s c i) + (∑ k, ∑ i, f (.repV k i) + (∑ j, f (.corr j) +
    (∑ s, ∑ k, ∑ e, f (.fwdList s k e) + (∑ s, ∑ i, f (.fwdC s i) +
    ∑ s, ∑ i, f (.fwdRet s i))))))))) := by
  rw [← rawEquiv.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- The edge from the sender `k` to `Z`. -/
def zEdge (s : Bool) (k : Fin 3) (i : Fin m) : Edg m :=
  match k with
  | 0 => .AZ s i
  | 1 => .AZ (!s) i
  | 2 => .LZ s i

/-- The far vertices that send to `N s`. -/
def nKind (s : Bool) : Fin 3 → Kind
  | 0 => .A s
  | 1 => .L s
  | 2 => .C s

/-- The edge from such a vertex to `N s`. -/
def nEdge (s : Bool) (k : Fin 3) (i : Fin m) : Edg m :=
  match k with
  | 0 => .AN s i
  | 1 => .LN s i
  | 2 => .CN s i

/-- The edge from the hub over which the difference for a session is sent. -/
def viaEdge : Ses m → Edg m
  | .list _ _ e => .VO e.1.2
  | .x s i => .NO (!s) i
  | .vL _ i => .VO i
  | .vC s i => .NO (!s) i
  | .ret _ _ => .OZ

/-- The near vertex to which the hub sends the difference for a session. -/
def via : Ses m → Vtx m
  | .list _ _ e => .fan e.1.2 .V
  | .x s i => .fan i (.N !s)
  | .vL _ i => .fan i .V
  | .vC s i => .fan i (.N !s)
  | .ret _ _ => .Z

def edge : Tr m → Edg m
  | .toZ s k i _ => zEdge s k i
  | .toN s k i => nEdge s k i
  | .toV s c i => if c then .CV s i else .AV s i
  | .repZ _ _ _ => .OZ
  | .repN s _ i => .NO s i
  | .repV _ i => .VO i
  | .corr j => viaEdge j
  | .fwdList s _ e => .CV s e.1.2
  | .fwdC s i => .LN (!s) i
  | .fwdRet s i => .AZ s (i + 1)

def tx : Tr m → Vtx m
  | .toZ s k i _ => .fan i (sender s k)
  | .toN s k i => .fan i (nKind s k)
  | .toV s c i => .fan i (if c then .C s else .A s)
  | .repZ _ _ _ => .Z
  | .repN s _ i => .fan i (.N s)
  | .repV _ i => .fan i .V
  | .corr _ => .O
  | .fwdList _ _ e => .fan e.1.2 .V
  | .fwdC s i => .fan i (.N !s)
  | .fwdRet _ _ => .Z

def rx : Tr m → Vtx m
  | .toZ _ _ _ _ => .Z
  | .toN s _ i => .fan i (.N s)
  | .toV _ _ i => .fan i .V
  | .repZ _ _ _ => .O
  | .repN _ _ _ => .O
  | .repV _ _ => .O
  | .corr j => via j
  | .fwdList s _ e => .fan e.1.2 (.C s)
  | .fwdC s i => .fan i (.L !s)
  | .fwdRet s i => .fan (i + 1) (.A s)

def time : Tr m → ℕ
  | .toZ _ _ _ _ => 0
  | .toN _ _ _ => 0
  | .toV _ _ _ => 0
  | .repZ _ _ _ => 1
  | .repN _ _ _ => 1
  | .repV _ _ => 1
  | .corr _ => 2
  | .fwdList _ _ _ => 3
  | .fwdC _ _ => 3
  | .fwdRet _ _ => 3

/-- The difference that the hub sends for a session: the message minus a symbol that the destination
knows. -/
def diff : Ses m → Msg (Ses m) F →ₗ[F] F
  | .list s k e => entry s k e.1.1 e.1.2 - msg (.ret s e.1.2)
  | .x s i => msg (.x s i) - symN (!s) 0 i
  | .vL s i => msg (.vL s i) - symA false i
  | .vC s i => msg (.vC s i) - msg (.vL (!s) i)
  | .ret s i => msg (.ret s i) - entry s 0 (i + 1) i

def sym : Tr m → Msg (Ses m) F →ₗ[F] F
  | .toZ s k i j => entry s k i j
  | .toN s k i => symN s k i
  | .toV s c i => if c then msg (.vC s i) else symA s i
  | .repZ s q j => entry s q.1.1 q.1.2 j - entry s 0 0 j
  | .repN s c i => symN s (if c then 2 else 1) i - symN s 0 i
  | .repV k i => (match k with
      | 0 => symA true i
      | 1 => msg (.vC false i)
      | 2 => msg (.vC true i)) - symA false i
  | .corr j => diff j
  | .fwdList s k e => diff (.list s k e)
  | .fwdC s i => diff (.vC s i)
  | .fwdRet s i => diff (.ret s i)

end Tr

/-! ### What the vertices can compute -/

omit [NeZero m] in
theorem entry_zero {s : Bool} {k : Fin 3} {i : Fin m} {z : Msg (Ses m) F}
    (h : ∀ t (ht : i ≠ t), z ⟨.list s k ⟨(i, t), ht⟩, 0⟩ = 0) (j : Fin m) : entry s k i j z = 0 := by
  unfold entry
  split_ifs with hj
  · exact h j hj
  · rw [LinearMap.neg_apply, LinearMap.sum_apply, neg_eq_zero]
    exact Finset.sum_eq_zero fun t _ => h t t.2

omit [NeZero m] in
/-- A completed list has the sum zero. -/
theorem entry_sum (s : Bool) (k : Fin 3) (i : Fin m) (z : Msg (Ses m) F) :
    ∑ j, entry s k i j z = 0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have h1 : entry s k i i z = -∑ t : {t : Fin m // i ≠ t}, msg (.list s k ⟨(i, t), t.2⟩) z := by
    simp [entry, LinearMap.sum_apply]
  have h2 : ∑ j ∈ univ.erase i, entry s k i j z =
      ∑ t : {t : Fin m // i ≠ t}, msg (.list s k ⟨(i, t), t.2⟩) z := by
    rw [Finset.sum_subtype (univ.erase i) (p := fun t => i ≠ t) (by simp [eq_comm])
      fun j => entry s k i j z]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [entry, t.2]
  rw [h1, h2, neg_add_cancel]

/-- If all reports vanish, then all differences vanish: the hub can compute them. -/
theorem hub {z : Msg (Ses m) F} (hZ : ∀ s q j, Tr.sym (.repZ s q j) z = 0)
    (hN : ∀ s c i, Tr.sym (.repN s c i) z = 0) (hV : ∀ k i, Tr.sym (.repV k i) z = 0) (j : Ses m) :
    Tr.diff j z = 0 := by
  -- all lists for the same side agree
  have e1 : ∀ s k i j, j ≠ 0 → entry s k i j z = entry s 0 0 j z := by
    intro s k i j hj
    by_cases hq : (k, i) = ((0, 0) : Fin 3 × Fin m)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq; rfl
    · have := hZ s ⟨(k, i), hq⟩ ⟨j, hj⟩
      simpa [Tr.sym, sub_eq_zero] using this
  have e2 : ∀ s k i j, entry s k i j z = entry s 0 0 j z := by
    intro s k i j
    by_cases hj : j = 0
    · subst hj
      have h1 := entry_sum s k i z
      have h2 := entry_sum s 0 0 z
      rw [← Finset.add_sum_erase _ _ (mem_univ 0)] at h1 h2
      rw [Finset.sum_congr rfl fun j hj => e1 s k i j (Finset.ne_of_mem_erase hj)] at h1
      linear_combination h1 - h2
    · exact e1 s k i j hj
  have n1 : ∀ s i, msg (.vL s i) z = symA s i z := by
    intro s i
    have := hN s false i
    simp only [Tr.sym, symN, LinearMap.sub_apply, LinearMap.add_apply, Bool.false_eq_true, ite_false,
      e2 s 2 i i, e2 s 0 i i] at this
    linear_combination this
  have n2 : ∀ s i, msg (.vC s i) z + msg (.ret s i) z = symA s i z + entry s 0 0 i z := by
    intro s i
    have := hN s true i
    simp only [Tr.sym, symN, LinearMap.sub_apply, LinearMap.add_apply, ite_true, e2 s 0 i i] at this
    linear_combination this
  have v0 : ∀ s i, symA s i z = symA false i z := by
    intro s i
    cases s
    · rfl
    · have := hV 0 i
      simpa [Tr.sym, sub_eq_zero] using this
  have v1 : ∀ s i, msg (.vC s i) z = symA false i z := by
    intro s i
    cases s
    · have := hV 1 i
      simpa [Tr.sym, sub_eq_zero] using this
    · have := hV 2 i
      simpa [Tr.sym, sub_eq_zero] using this
  have r0 : ∀ s i, msg (.ret s i) z = entry s 0 0 i z := by
    intro s i
    have h1 := n2 s i
    rw [v1 s i, v0 s i] at h1
    linear_combination h1
  rcases j with ⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ <;>
    simp only [Tr.diff, LinearMap.sub_apply]
  · rw [e2, r0, sub_self]
  · have h1 : symA s i z = msg (.x s i) z - entry (!s) 1 i i z := rfl
    have h2 : symN (!s) 0 i z = symA (!s) i z + entry (!s) 0 i i z := rfl
    rw [v0, e2] at h1
    rw [h2, v0, e2]
    linear_combination -h1
  · rw [n1, v0, sub_self]
  · rw [n1, v0, v1, sub_self]
  · rw [e2, r0, sub_self]

/-- The code. -/
def fanCode (F : Type) [Field F] (hm : 2 ≤ m) : Code (fans m) (fanSess m) F (fun _ => 1) :=
  linCode (Tr m) Tr.edge Tr.tx Tr.rx
    (by
      rintro (⟨s, k, i, j⟩ | ⟨s, k, i⟩ | ⟨s, c, i⟩ | ⟨s, q, j⟩ | ⟨s, c, i⟩ | ⟨k, i⟩ | j | ⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩)
      · fin_cases k <;> exact .inl rfl
      · fin_cases k <;> exact .inl rfl
      · cases c <;> exact .inl rfl
      · exact .inr rfl
      · exact .inl rfl
      · exact .inl rfl
      · rcases j with ⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩
        · exact .inr rfl
        · exact .inr rfl
        · exact .inr rfl
        · exact .inr rfl
        · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inr rfl)
    Tr.time Tr.sym
    (by
      rintro (⟨s, k, i, j⟩ | ⟨s, k, i⟩ | ⟨s, c, i⟩ | ⟨s, q, j⟩ | ⟨s, c, i⟩ | ⟨k, i⟩ | j | ⟨s, k, e⟩ | ⟨s, i⟩ | ⟨s, i⟩) z hx hk
      · exact entry_zero (fun t ht => hx (.list s k ⟨(i, t), ht⟩) rfl) j
      · fin_cases k
        · have h1 : entry s 0 i i z = 0 := entry_zero (fun t ht => hx (.list s 0 ⟨(i, t), ht⟩) rfl) i
          have h2 : entry (!s) 1 i i z = 0 := entry_zero (fun t ht => hx (.list (!s) 1 ⟨(i, t), ht⟩)
            (by simp [fanSess, sender, Tr.tx, Tr.nKind])) i
          have h3 : msg (.x s i) z = 0 := hx (.x s i) rfl
          show msg (.x s i) z - entry (!s) 1 i i z + entry s 0 i i z = 0
          rw [h1, h2, h3]; ring
        · have h1 : entry s 2 i i z = 0 := entry_zero (fun t ht => hx (.list s 2 ⟨(i, t), ht⟩) rfl) i
          have h3 : msg (.vL s i) z = 0 := hx (.vL s i) rfl
          show msg (.vL s i) z + entry s 2 i i z = 0
          rw [h1, h3]; ring
        · have h1 : msg (.vC s i) z = 0 := hx (.vC s i) rfl
          have h3 : msg (.ret s i) z = 0 := hx (.ret s i) rfl
          show msg (.vC s i) z + msg (.ret s i) z = 0
          rw [h1, h3]; ring
      · cases c
        · have h2 : entry (!s) 1 i i z = 0 := entry_zero (fun t ht => hx (.list (!s) 1 ⟨(i, t), ht⟩)
            (by simp [fanSess, sender, Tr.tx])) i
          have h3 : msg (.x s i) z = 0 := hx (.x s i) rfl
          show msg (.x s i) z - entry (!s) 1 i i z = 0
          rw [h2, h3]; ring
        · exact hx (.vC s i) rfl
      · have h1 : entry s q.1.1 q.1.2 j z = 0 := hk (.toZ s q.1.1 q.1.2 j) rfl Nat.zero_lt_one
        have h2 : entry s 0 0 j z = 0 := hk (.toZ s 0 0 j) rfl Nat.zero_lt_one
        show entry s q.1.1 q.1.2 j z - entry s 0 0 j z = 0
        rw [h1, h2, sub_zero]
      · have h1 : symN s (if c then 2 else 1) i z = 0 :=
          hk (.toN s (if c then 2 else 1) i) rfl Nat.zero_lt_one
        have h2 : symN s 0 i z = 0 := hk (.toN s 0 i) rfl Nat.zero_lt_one
        show symN s (if c then 2 else 1) i z - symN s 0 i z = 0
        rw [h1, h2, sub_zero]
      · have h0 : symA false i z = 0 := hk (.toV false false i) rfl Nat.zero_lt_one
        have h1 : symA true i z = 0 := hk (.toV true false i) rfl Nat.zero_lt_one
        have h2 : msg (.vC false i) z = 0 := hk (.toV false true i) rfl Nat.zero_lt_one
        have h3 : msg (.vC true i) z = 0 := hk (.toV true true i) rfl Nat.zero_lt_one
        fin_cases k
        · show symA true i z - symA false i z = 0
          rw [h0, h1, sub_zero]
        · show msg (.vC false i) z - symA false i z = 0
          rw [h0, h2, sub_zero]
        · show msg (.vC true i) z - symA false i z = 0
          rw [h0, h3, sub_zero]
      · exact hub (fun s q j => hk (.repZ s q j) rfl Nat.one_lt_two)
          (fun s c i => hk (.repN s c i) rfl Nat.one_lt_two) (fun k i => hk (.repV k i) rfl Nat.one_lt_two) j
      · exact hk (.corr (.list s k e)) rfl (Nat.lt_succ_self 2)
      · exact hk (.corr (.vC s i)) rfl (Nat.lt_succ_self 2)
      · exact hk (.corr (.ret s i)) rfl (Nat.lt_succ_self 2))
    (by
      have next : ∀ i : Fin m, i + 1 ≠ i := fan_next hm
      rintro (⟨s, k, ⟨⟨i, j⟩, hij⟩⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩ | ⟨s, i⟩) z hx hk
      · have hij' : i ≠ j := hij
        have h1 : entry s k i j z - msg (.ret s j) z = 0 := hk (.fwdList s k ⟨(i, j), hij⟩) rfl
        have h2 : msg (.ret s j) z = 0 := hx (.ret s j) rfl
        have h3 : entry s k i j z = z ⟨.list s k ⟨(i, j), hij⟩, 0⟩ := by simp [entry, hij', msg]
        rw [h2, h3, sub_zero] at h1
        exact h1
      · have h1 : msg (.x s i) z - symN (!s) 0 i z = 0 := hk (.corr (.x s i)) rfl
        have h2 : symN (!s) 0 i z = 0 := hk (.toN (!s) 0 i) rfl
        rw [h2, sub_zero] at h1
        exact h1
      · have h1 : msg (.vL s i) z - symA false i z = 0 := hk (.corr (.vL s i)) rfl
        have h2 : symA false i z = 0 := hk (.toV false false i) rfl
        rw [h2, sub_zero] at h1
        exact h1
      · have h1 : msg (.vC s i) z - msg (.vL (!s) i) z = 0 := hk (.fwdC s i) rfl
        have h2 : msg (.vL (!s) i) z = 0 := hx (.vL (!s) i) rfl
        rw [h2, sub_zero] at h1
        exact h1
      · have h1 : msg (.ret s i) z - entry s 0 (i + 1) i z = 0 := hk (.fwdRet s i) rfl
        have h2 : entry s 0 (i + 1) i z = z ⟨.list s 0 ⟨(i + 1, i), next i⟩, 0⟩ := by
          simp [entry, next i, msg]
        have h3 := hx (.list s 0 ⟨(i + 1, i), next i⟩) rfl
        rw [h2, h3, sub_zero] at h1
        exact h1)

theorem fanCode_linear (hm : 2 ≤ m) : (fanCode F hm).IsLinear := fun i => ⟨Tr.sym i, fun _ => rfl⟩

theorem fanCode_stage (hm : 2 ≤ m) : ∀ i, (fanCode F hm).time i < 4 := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [fanCode, linCode, Tr.time]

end PlanarGap

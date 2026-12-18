import SixCode
namespace SixCode

theorem ev_agree (f g : Inputs) (ts : List Term) (t : Nat)
    (agree : ∀ p ∈ ts, sh (f p.1) p.2 t = sh (g p.1) p.2 t) :
    ev f ts t = ev g ts t := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u,k⟩
    simp only [ev]
    have hh := agree (u,k) (by simp)
    change sh (f u) k t = sh (g u) k t at hh
    rw [hh, ih]
    intro p hp
    exact agree p (List.mem_cons_of_mem _ hp)

theorem causalUnique (x y : Inputs)
    (hyI : ∀ (j : Fin 12) t, y j.val t = x j.val t)
    (hyG : ∀ (w : Fin 94) t, y (w.val+12) t = ev y (gate (w.val+12)) t)
    (t : Nat) (v : Fin 106) : y v.val t = encode x v.val t := by
  induction t using Nat.strongRecOn generalizing v with
  | ind t ih =>
    by_cases hv : v.val < 12
    · exact (hyI ⟨v.val,hv⟩ t).trans (nativeInput x ⟨v.val,hv⟩ t).symm
    · have h0 := v.isLt
      let w : Fin 94 := ⟨v.val-12, by omega⟩
      have hw : w.val+12 = v.val := by dsimp [w]; omega
      rw [← hw,hyG,gateCorrect]
      apply ev_agree
      intro p hp
      rcases p with ⟨u,k⟩
      change sh (y u) k t = sh (encode x u) k t
      have ok := (List.all_eq_true.mp (allPast w)) (u,k) hp
      have bounds : u < 106 ∧ 0 < k := of_decide_eq_true ok
      by_cases hk : k ≤ t
      · simp only [sh,if_pos hk]
        exact ih (t-k) (by have h := bounds.2; omega) ⟨u,bounds.1⟩
      · simp [sh,hk]

private theorem xorFour (a b c d : Bool) : xb (xb a b) (xb c d) = xb (xb a c) (xb b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem ev_linear (x y : Inputs) (ps : List Term) (t : Nat) :
    ev (fun j k => xb (x j k) (y j k)) ps t = xb (ev x ps t) (ev y ps t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [ev,sh_xor,ih]
    exact xorFour _ _ _ _

theorem binaryLinear (x y : Inputs) (v t : Nat) :
    encode (fun j k => xb (x j k) (y j k)) v t = xb (encode x v t) (encode y v t) :=
  ev_linear x y (row v) t

end SixCode
#print axioms SixCode.causalUnique
#print axioms SixCode.binaryLinear


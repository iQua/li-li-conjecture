import PlanarGap.Fans

/-!
# Three fans

For `m = 3`, the network with `m` fans is the network with 29 vertices of the paper.
-/

namespace PlanarGap

/-- The number of a kind of vertex in the order `U, V, Y, A, B, C, D, L, R`. -/
def kindNo : Kind → ℕ
  | .N false => 0
  | .V => 1
  | .N true => 2
  | .A false => 3
  | .A true => 4
  | .C false => 5
  | .C true => 6
  | .L false => 7
  | .L true => 8

/-- The vertex of the 29-vertex network. -/
def vtxNo : Vtx 3 → Fin 29
  | .O => 0
  | .Z => 1
  | .fan i k => Fin.ofNat 29 (9 * i + 2 + kindNo k)

/-- The edge of the 29-vertex network. -/
def edgNo : Edg 3 → Fin 52
  | .OZ => 51
  | .VO i => Fin.ofNat 52 (17 * i + 15)
  | .NO s i => Fin.ofNat 52 (17 * i + if s then 16 else 14)
  | .AZ s i => Fin.ofNat 52 (17 * i + if s then 3 else 0)
  | .AN s i => Fin.ofNat 52 (17 * i + if s then 5 else 1)
  | .AV s i => Fin.ofNat 52 (17 * i + if s then 4 else 2)
  | .CN s i => Fin.ofNat 52 (17 * i + if s then 9 else 6)
  | .CV s i => Fin.ofNat 52 (17 * i + if s then 8 else 7)
  | .LZ s i => Fin.ofNat 52 (17 * i + if s then 12 else 10)
  | .LN s i => Fin.ofNat 52 (17 * i + if s then 13 else 11)

/-- The session of the 29-vertex network with the same ends. -/
def sesNo (j : Ses 3) : Fin 60 :=
  ((List.finRange 60).find? fun j' => sess.src j' = vtxNo ((fanSess 3).src j) ∧
    sess.dst j' = vtxNo ((fanSess 3).dst j)).getD 0

/-- For `m = 3` we get the network, the capacities and the sessions of Theorem 1. -/
theorem fans_three : Function.Bijective vtxNo ∧ Function.Bijective edgNo ∧
    Function.Bijective sesNo ∧
    (∀ e, net.ends (edgNo e) = (vtxNo ((fans 3).ends e).1, vtxNo ((fans 3).ends e).2) ∨
      net.ends (edgNo e) = (vtxNo ((fans 3).ends e).2, vtxNo ((fans 3).ends e).1)) ∧
    (∀ e, cap (edgNo e) = fanCap 3 e) ∧
    ∀ j, sess.src (sesNo j) = vtxNo ((fanSess 3).src j) ∧
      sess.dst (sesNo j) = vtxNo ((fanSess 3).dst j) := by
  have c1 : Fintype.card (Vtx 3) = Fintype.card (Fin 29) := by decide +kernel
  have c2 : Fintype.card (Edg 3) = Fintype.card (Fin 52) := by decide +kernel
  have c3 : Fintype.card (Ses 3) = Fintype.card (Fin 60) := by decide +kernel
  have i1 : ∀ u v, vtxNo u = vtxNo v → u = v := by decide +kernel
  have i2 : ∀ u v, edgNo u = edgNo v → u = v := by decide +kernel
  have i3 : ∀ u v, sesNo u = sesNo v → u = v := by decide +kernel
  exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v => i1 u v, c1⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v => i2 u v, c2⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun u v => i3 u v, c3⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end PlanarGap

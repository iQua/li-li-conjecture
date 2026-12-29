import PlanarGap.Data
import PlanarGap.Linear

/-!
# The network with 29 vertices and its code
-/

open Finset

namespace PlanarGap

/-! ### Decidability of paths -/

section
variable {V E : Type} [DecidableEq V]

instance (N : Net V E) (e : E) (a b : V) : Decidable (N.Joins e a b) := by
  unfold Net.Joins; infer_instance

instance decWalk (N : Net V E) : ∀ (a : V) (p : List (E × V)) (b : V), Decidable (N.IsWalk a p b)
  | a, [], b => inferInstanceAs (Decidable (a = b))
  | _, x :: p, b => by
    have := decWalk N x.2 p b
    unfold Net.IsWalk; infer_instance

instance (N : Net V E) (a : V) (p : List (E × V)) (b : V) : Decidable (N.IsPath a p b) := by
  unfold Net.IsPath; infer_instance

instance (N : Net V E) (X : V → Prop) [DecidablePred X] : DecidablePred (N.Crosses X) := fun e => by
  unfold Net.Crosses; infer_instance

end

/-! ### The network -/

/-- Table lookup. -/
def pick (n : ℕ) [NeZero n] (l : List (ℕ × ℕ)) (i : ℕ) : Fin n × Fin n :=
  let p := l.getD i (0, 0)
  (Fin.ofNat n p.1, Fin.ofNat n p.2)

/-- The network. Vertex 0 is `O` and vertex 1 is `Z`. -/
def net : Net (Fin 29) (Fin 52) where
  ends e := pick 29 Data.endsT e

/-- The 60 sessions. -/
def sess : Sess (Fin 29) (Fin 60) where
  src j := (pick 29 Data.sessT j).1
  dst j := (pick 29 Data.sessT j).2

/-- The capacities, with 38 on the edge `OZ`. -/
def cap (e : Fin 52) : ℕ := Data.capT.getD e 0

/-- The edge `OZ`. -/
def oz : Fin 52 := 51

/-- The graph is simple, all capacities are positive, their sum is 227, and the 60 sessions join
distinct ordered pairs of distinct vertices. -/
theorem net_basic :
    (∀ e, (net.ends e).1 ≠ (net.ends e).2) ∧
    (∀ e f, e ≠ f → net.ends e ≠ net.ends f ∧ net.ends e ≠ (net.ends f).swap) ∧
    (∀ e, 0 < cap e) ∧ ∑ e, cap e = 227 ∧ net.ends oz = (0, 1) ∧
    (∀ j, sess.src j ≠ sess.dst j) ∧
    Function.Injective fun j => (sess.src j, sess.dst j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  have : ∀ i j, (sess.src i, sess.dst i) = (sess.src j, sess.dst j) → i = j := by decide +kernel
  exact this

/-! ### The tables describe the network of the paper

Vertex `9 i + 2 + k` is number `k` in fan `i + 1`, in the order `U, V, Y, A, B, C, D, L, R`. -/

/-- The fan of a vertex other than `O` and `Z`, counted from 0. -/
def fanOf (v : Fin 29) : ℕ := (v.1 - 2) / 9

/-- The position in the list `U, V, Y, A, B, C, D, L, R`. -/
def kind (v : Fin 29) : ℕ := (v.1 - 2) % 9

/-- The edges of one fan with their capacities, as in Fig. 2: `AZ, AU, AV, BZ, BV, BY, CU, CV, DV, DY,
LZ, LU, RZ, RY`, and the edges from `U, V, Y` to `O`. `Z` and `O` have the numbers 10 and 9. -/
def fanEdges : List (ℕ × ℕ × ℕ) :=
  [(3, 10, 5), (3, 0, 1), (3, 1, 1), (4, 10, 5), (4, 1, 1), (4, 2, 1), (5, 0, 1), (5, 1, 7),
   (6, 1, 7), (6, 2, 1), (7, 10, 2), (7, 0, 2), (8, 10, 2), (8, 2, 2), (0, 9, 4), (1, 9, 17),
   (2, 9, 4)]

/-- The vertex with number `k` in fan `i + 1`, where 9 stands for `O` and 10 for `Z`. -/
def vertex (i k : ℕ) : Fin 29 := Fin.ofNat 29 (if k < 9 then 9 * i + 2 + k else k - 9)

/-- The 52 edges are the 17 edges of each fan and `OZ`. -/
theorem net_fans : (∀ (i : Fin 3) (k : Fin 17),
    net.ends (Fin.ofNat 52 (17 * i + k)) =
      (vertex i (fanEdges.getD k (0, 0, 0)).1, vertex i (fanEdges.getD k (0, 0, 0)).2.1) ∧
    cap (Fin.ofNat 52 (17 * i + k)) = (fanEdges.getD k (0, 0, 0)).2.2) ∧
    net.ends oz = (0, 1) ∧ cap oz = 38 := by decide +kernel

/-- The pairs of Table I: local, list and return sessions. -/
def IsPair (s t : Fin 29) : Prop :=
  2 ≤ s.1 ∧ 2 ≤ t.1 ∧
  ((fanOf s = fanOf t ∧ (kind s, kind t) ∈ [(3, 2), (4, 0), (7, 1), (8, 1), (5, 8), (6, 7)]) ∨
   (fanOf s ≠ fanOf t ∧ ((kind s ∈ [3, 4, 7] ∧ kind t = 5) ∨ (kind s ∈ [3, 4, 8] ∧ kind t = 6))) ∨
   (fanOf t = (fanOf s + 1) % 3 ∧ (kind s, kind t) ∈ [(5, 3), (6, 4)]))

instance (s t : Fin 29) : Decidable (IsPair s t) := by unfold IsPair; infer_instance

/-- The sessions are exactly the pairs of Table I. -/
theorem sess_pairs : ∀ s t, (∃ j, sess.src j = s ∧ sess.dst j = t) ↔ IsPair s t := by
  decide +kernel

/-! ### The code -/

/-- Transmission `i` of the table: edge, sender, receiver and stage. -/
def tr (i : Fin 227) : ℕ × ℕ × ℕ × ℕ := Data.sendT.getD i (0, 0, 0, 0)

/-- The code with 227 transmissions. -/
def scheme : Scheme net sess 227 where
  edge i := Fin.ofNat 52 (tr i).1
  tx i := Fin.ofNat 29 (tr i).2.1
  rx i := Fin.ofNat 29 (tr i).2.2.1
  stage i := (tr i).2.2.2
  rows := Data.rowT
  cert i := Data.certT.getD i []
  dec m := Data.decT.getD m []
  joins := by decide +kernel
  cert_known := by decide +kernel
  cert_eq := by decide +kernel
  dec_known := by decide +kernel
  dec_eq := by decide +kernel

theorem scheme_stage : ∀ i, scheme.stage i < 4 := by decide +kernel

/-- The code uses every edge exactly to its capacity. -/
theorem scheme_count : ∀ e, (univ.filter fun i => scheme.edge i = e).card = cap e := by
  decide +kernel

/-- The number of transmissions in each stage. -/
theorem scheme_stages : ∀ t : Fin 4,
    (univ.filter fun i => scheme.stage i = t).card = [66, 53, 60, 48].getD t 0 := by
  decide +kernel

/-- Over every field, a linear code delivers `n` symbols per session in `n + 3` rounds. -/
theorem linear_code (F : Type) [Field F] (n : ℕ) :
    ∃ P : Code net sess F (fun _ => n), P.IsLinear ∧ P.InRounds cap (n + 3) := by
  have h : ∃ P : Code net sess F (fun _ => 1 * n), P.IsLinear ∧ P.InRounds cap (n + 3) :=
    ⟨(scheme.code F).pipeline n, scheme.pipeline_linear F n,
      (scheme.code F).pipeline_inRounds n (s := 4) scheme_stage
        (fun e => le_of_eq (scheme_count e))⟩
  have e : (fun _ : Fin 60 => 1 * n) = fun _ => n := funext fun _ => Nat.one_mul n
  rwa [e] at h

theorem scheme_ach : Ach net sess 2 cap (fun _ => 1) :=
  ⟨scheme.code (ZMod 2), scheme_count⟩

theorem scheme_lin (F : Type) [Field F] : LinAch net sess F cap (fun _ => 1) :=
  ⟨scheme.code F, scheme.code_linear F, scheme_count⟩

end PlanarGap

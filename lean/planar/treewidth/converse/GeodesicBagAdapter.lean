import WeightedGraphDistance

namespace FractionalRouting.GraphMetric

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem exists_cobag_cost_walk (w : Link G → Nat) (hconn : G.Connected)
    (C : V → V → Nat → Prop) (zero : ∀ x, C x x 0)
    (step : ∀ x y z k, G.Adj x y → C y z k → C x z (distance G w x y + k))
    (a b : V) : ∃ k ≤ distance G w a b, C a b k := by
  have aux {u v : V} (p : G.Walk u v) :
      C u v (p.darts.map fun d => distance G w d.fst d.snd).sum := by
    induction p with
    | nil => exact zero _
    | cons h p ih => exact step _ _ _ _ h ih
  rcases shortest_walk w (hconn a b) with ⟨p,hp⟩
  refine ⟨_, ?_, aux p⟩
  exact (walk_metric_cost_le w p).trans (le_of_eq hp)

def finOfNat {n : Nat} (hn : 0 < n) (x : Nat) : Fin n :=
  if hx : x < n then ⟨x,hx⟩ else ⟨0,hn⟩

@[simp] theorem finOfNat_valid {n : Nat} (hn : 0 < n) {x : Nat} (hx : x < n) :
    finOfNat hn x = ⟨x,hx⟩ := by simp [finOfNat, hx]

@[simp] theorem finOfNat_fin {n : Nat} (hn : 0<n) (x : Fin n) :
    finOfNat hn x.val = x := by simp [finOfNat,x.isLt]

noncomputable def distanceNat {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (x y : Nat) : Nat := distance G w (finOfNat hn x) (finOfNat hn y)

def adjNat {n : Nat} (G : SimpleGraph (Fin n)) (hn : 0 < n) (x y : Nat) : Prop :=
  x < n ∧ y < n ∧ G.Adj (finOfNat hn x) (finOfNat hn y)

theorem distanceNat_self {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (x : Nat) : distanceNat G w hn x x = 0 := distance_self w _

theorem distanceNat_symm {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (hconn : G.Connected) (x y : Nat) :
    distanceNat G w hn x y = distanceNat G w hn y x := distance_symm w hconn _ _

theorem distanceNat_triangle {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (hconn : G.Connected) (x y z : Nat) :
    distanceNat G w hn x z ≤ distanceNat G w hn x y + distanceNat G w hn y z :=
  distance_triangle w hconn _ _ _

theorem distanceNat_even {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (hconn : G.Connected) (x y : Nat) :
    distanceNat G (fun e => 2*w e) hn x y % 2 = 0 := by
  unfold distanceNat
  rw [distance_scale _ _ (hconn _ _)]
  omega

/-- In a parent-first numbering of vertices, this supplies the
    usual root geodesic on actual physical edges. The caller may package
    the chain in any logically equivalent inductive chain type. -/
theorem root_geodesic_chain_nat {n : Nat} (G : SimpleGraph (Fin n)) (w : Link G → Nat)
    (hn : 0 < n) (hconn : G.Connected) (z : Nat) (hz : z < n)
    (C : Nat → Nat → Prop) (zero : ∀ x, C x x)
    (step : ∀ x y t, adjNat G hn x y →
      distanceNat G w hn 0 x + distanceNat G w hn x z = distanceNat G w hn 0 z →
      C y t → C x t) : C 0 z := by
  let root := finOfNat hn 0
  let target := finOfNat hn z
  rcases shortest_path_splits_everywhere w hconn root target with ⟨p,_,hp⟩
  have aux {u v : Fin n} (q : G.Walk u v)
      (splits : ∀ x ∈ q.support, distance G w root x + distance G w x target =
        distance G w root target) : C u.val v.val := by
    induction q with
    | nil => exact zero _
    | @cons u j v h q ih =>
        have hAdj : adjNat G hn u.val j.val :=
          ⟨u.isLt,j.isLt,by simpa [adjNat] using h⟩
        have hSplit := splits u (by simp)
        have hx : distanceNat G w hn 0 u.val + distanceNat G w hn u.val z =
          distanceNat G w hn 0 z := by simpa only [distanceNat,finOfNat_fin] using hSplit
        exact step _ _ _ hAdj hx (ih (fun x hx => splits x (by simp [hx])))
  have proof := aux p.val hp
  simpa [root,target,finOfNat_valid hn hn,finOfNat_valid hn hz] using proof

end FractionalRouting.GraphMetric

#print axioms FractionalRouting.GraphMetric.root_geodesic_chain_nat
#print axioms FractionalRouting.GraphMetric.exists_cobag_cost_walk


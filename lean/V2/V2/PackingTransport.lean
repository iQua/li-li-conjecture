import InputFamily
import V2.Relaxed174Primal

/-! Instance-independent transport of exact path packings from the
Nat-indexed certificate presentation (`V2.Case`) onto an edge-labelled
physical graph with the same indexed cables and terminals, together with a
flat form of the shared edge-load check. `Relaxed174PackingLink` does this
transport for the 174-vertex graph; this module is used for the 574- and
165-vertex graphs.

`RoutingFeasibleOn` is exactly the hypothesis shape of the
`codingBeatsAllFractionalRouting` theorems: arbitrary finite supports of
genuine undirected walks on the physical graph, nonnegative real weights, one
shared unit budget per physical edge. -/

namespace V2
open LiLi.InputFamily LiLi.RoutingMetric
open scoped BigOperators

/-- Fractional routing at common rate `r` on an edge-labelled physical graph:
finitely many undirected walks per session with nonnegative real weights, every
session receives at least `r`, and every physical edge carries total weight at
most one. Both traversal directions and repeated traversals are charged. -/
def RoutingFeasibleOn {V E I : Type} [Fintype E] [DecidableEq E] [Fintype I]
    (G : EdgeGraph V E) (source sink : I → V) (r : ℝ) : Prop :=
  ∃ (P : I → Type) (_ : ∀ i, Fintype (P i))
    (route : ∀ i, P i → UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true)
      (source i) (sink i))
    (flow : ∀ i, P i → ℝ),
    (∀ i p, 0 ≤ flow i p) ∧ (∀ i, r ≤ ∑ p, flow i p) ∧
    (∀ e, (∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) ≤ 1)

section Lift
variable {E : Type} [DecidableEq E] {n : Nat} {tl hd : E → Nat}

/-- A walk in the Nat-indexed presentation is a walk on any edge-labelled graph
with the same endpoint table, with the same edge identities and multiplicities. -/
theorem exists_liftedWalk (G : EdgeGraph (Fin n) E)
    (me : ∀ e, (G.endpoint e false).val = tl e ∧ (G.endpoint e true).val = hd e)
    {a b : Nat} (w : UWalk tl hd a b) :
    ∀ u : Fin n, u.val = a →
      ∃ (v : Fin n) (q : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) u v),
        v.val = b ∧ ∀ e, q.edgeUsage e = w.edgeUsage e := by
  induction w with
  | nil a =>
    intro u hu
    exact ⟨u, .nil u, hu, fun _ => rfl⟩
  | forward e p ih =>
    intro u hu
    obtain rfl : u = G.endpoint e false := Fin.ext (hu.trans (me e).1.symm)
    obtain ⟨v, q, hv, hq⟩ := ih (G.endpoint e true) (me e).2
    refine ⟨v, .forward e q, hv, fun g => ?_⟩
    change (if e = g then 1 else 0) + q.edgeUsage g = (if e = g then 1 else 0) + p.edgeUsage g
    rw [hq g]
  | backward e p ih =>
    intro u hu
    obtain rfl : u = G.endpoint e true := Fin.ext (hu.trans (me e).2.symm)
    obtain ⟨v, q, hv, hq⟩ := ih (G.endpoint e false) (me e).1
    refine ⟨v, .backward e q, hv, fun g => ?_⟩
    change (if e = g then 1 else 0) + q.edgeUsage g = (if e = g then 1 else 0) + p.edgeUsage g
    rw [hq g]

end Lift

/-- A feasible packing for the certificate presentation is feasible on the
physical graph with the same indexed cables and the same indexed terminals. -/
theorem routingFeasibleOn_of_case {c : Case} {n D M : Nat}
    (hD : c.demands.size = D) (hM : c.edges.size = M)
    (G : EdgeGraph (Fin n) (Fin M)) (source sink : Fin D → Fin n)
    (me : ∀ e : Fin M, (G.endpoint e false).val = c.edges[e.val]!.u ∧
                       (G.endpoint e true).val = c.edges[e.val]!.v)
    (mt : ∀ i : Fin D, (source i).val = c.demands[i.val]!.src ∧
                       (sink i).val = c.demands[i.val]!.dst)
    {r : ℝ} (f : RoutingFeasible c r) : RoutingFeasibleOn G source sink r := by
  subst hD
  subst hM
  have lift : ∀ i (p : f.P i),
      ∃ q : UWalk (fun e => G.endpoint e false) (fun e => G.endpoint e true) (source i) (sink i),
        ∀ e, q.edgeUsage e = (f.route i p).edgeUsage e := by
    intro i p
    obtain ⟨v, q, hv, hq⟩ :=
      exists_liftedWalk (tl := tail c) (hd := head c) G me (f.route i p) (source i) (mt i).1
    obtain rfl : v = sink i := Fin.ext (hv.trans (mt i).2.symm)
    exact ⟨q, hq⟩
  refine ⟨f.P, f.finite, fun i p => (lift i p).choose, f.flow, f.positive, f.each, fun e => ?_⟩
  have huse : ∀ i (p : f.P i), ((lift i p).choose).edgeUsage e = (f.route i p).edgeUsage e :=
    fun i p => (lift i p).choose_spec e
  simp only [huse]
  exact f.shared e

/-- Summing over sessions and then over the rows named by each session is the
same as summing over all rows, once every row names an existing session. -/
theorem flatLoad (c : Case) (rows : Array Route)
    (hname : ∀ j : Fin rows.size, rows[j.val]!.name < c.demands.size)
    (g : Fin rows.size → ℕ) :
    (∑ i : Fin c.demands.size, ∑ j : RowsOf rows i.val, g j.val) = ∑ j : Fin rows.size, g j := by
  let φ : (Σ i : Fin c.demands.size, RowsOf rows i.val) ≃ Fin rows.size :=
    { toFun := fun x => x.2.val
      invFun := fun j => ⟨⟨rows[j.val]!.name, hname j⟩, ⟨j, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        dsimp only at hj
        subst hj
        rfl
      right_inv := fun _ => rfl }
  calc (∑ i : Fin c.demands.size, ∑ j : RowsOf rows i.val, g j.val)
      = ∑ x : (Σ i : Fin c.demands.size, RowsOf rows i.val), g x.2.val :=
        (Fintype.sum_sigma (fun x : (Σ i : Fin c.demands.size, RowsOf rows i.val) => g x.2.val)).symm
    _ = ∑ j : Fin rows.size, g j := Fintype.sum_equiv φ _ _ (fun _ => rfl)

/-- `realise` with the shared-load hypothesis in flat form: one sum over all
rows per physical edge. -/
noncomputable def realiseFlat (c : Case) (rows : Array Route) (scale each : Nat)
    (hok : ∀ j : Fin rows.size, (decodePath c rows[j.val]!).isSome = true)
    (hs : 0 < scale)
    (hname : ∀ j : Fin rows.size, rows[j.val]!.name < c.demands.size)
    (hMass : ∀ i : Fin c.demands.size, (∑ j : RowsOf rows i.val, rows[j.val.val]!.amount) = each)
    (hLoad : ∀ e : Fin c.edges.size,
      (∑ j : Fin rows.size, rows[j.val]!.amount * rows[j.val]!.path.toList.count e.val) ≤ scale) :
    RoutingFeasible c ((each:ℝ)/scale) :=
  realise c rows scale each hok hs hMass (fun e =>
    (flatLoad c rows hname
      (fun j => rows[j.val]!.amount * rows[j.val]!.path.toList.count e.val)).trans_le (hLoad e))

#print axioms exists_liftedWalk
#print axioms routingFeasibleOn_of_case
#print axioms flatLoad
#print axioms realiseFlat
end V2

import SixCode
import SixRouting

namespace SixCode
def site (v : Nat) := (sites[v]?).getD []
def gateSite (v : Nat) := (site v).headD 999
def receiveSite (v : Nat) := (site v).getLastD 999
def edgeName (u v : Nat) : Nat × Nat := (min u v, max u v)
def edgeTag (l : List Nat) : Option (Nat×Nat) :=
  match l with
  | [u,v] => some (edgeName u v)
  | _ => none
def routeEdge (e : SixRouting.E) : Nat × Nat :=
  ((SixRouting.edge e).1.val, (SixRouting.edge e).2.val)
def edgeLoad (e : SixRouting.E) : Nat :=
  (sites.filter (fun l => edgeTag l == some (routeEdge e))).length

def localOK (w : Fin 94) : Bool :=
  let v := w.val + 12
  (gate v).all (fun (u,k) => (site u).contains (gateSite v) &&
    decide (0 < k ∧ u < 106))

def ownOrWire (v : Fin 106) : Bool :=
  let l := site v.val
  l.all (fun n => decide (n < 24)) &&
  match l with
  | [_] => true
  | [u,v] => (List.finRange 44).any (fun e => routeEdge e == edgeName u v)
  | _ => false

def flowOf (j : Fin 12) : SixRouting.K := ⟨j.val/4, by have h := j.isLt; omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem allLocal : ∀ w : Fin 94, localOK w = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem eachOwnOrWire : ∀ v : Fin 106, ownOrWire v = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem capacityExact : ∀ e : SixRouting.E, edgeLoad e = SixRouting.cap e := by decide
theorem vertexOrder : SixRouting.names.toList = vertices := by decide
theorem correctDemand : ∀ j : Fin 12,
    site j.val = [(SixRouting.dem (flowOf j)).1.val] ∧
    receiveSite (endAt j.val) = (SixRouting.dem (flowOf j)).2.val := by decide
theorem layoutSizes : vertices.length = 24 ∧ sites.length = 106 ∧
    taps.length = 106 ∧ ((taps.map List.length).sum = 150) := by decide

end SixCode
#print axioms SixCode.allLocal
#print axioms SixCode.correctDemand
#print axioms SixCode.capacityExact


import ScalarExtension
import FiniteGraphRouting

/-! An end-to-end currency adapter: physical undirected edge uses become
integer tolls in the dimension bound, then the actual fractional routing
on those same shared edges. The only external theorem here is the metric
embedding on the doubled integer tolls, whose proof is the width-two lemma. -/
namespace WidthTwoV2.CodedToRouting

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget WidthTwoV2.ScalarExtension
open FractionalRouting.GraphMetric
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F : Type*} {V I : Type} [Field F] {G : SimpleGraph V}
variable [DecidableEq I] [DecidableEq V] [Fintype I]

structure PhysicalSend (G : SimpleGraph V) (I F : Type*) where
  dart : G.Dart
  row : I → F

def PhysicalSend.tolled (step : PhysicalSend G I F) (w : Link G → Nat) : Send F V I :=
  ⟨step.dart.fst,step.dart.snd,step.row,w (linkOf step.dart)⟩

def wireLedger (steps : List (PhysicalSend G I F)) : List (Link G) :=
  steps.map fun s => linkOf s.dart

def physicalPrice (w : Link G → Nat) (s : List (PhysicalSend G I F)) :=
  s.map fun step => step.tolled w

/-- The one-use events of the real fixed schedule. A sent row must come
from the sender's initial inputs and earlier arrivals; only its receiver's
knowledge span increases. Every use carries a dart of the same supply graph. -/
inductive PhysicalRun : Local F V I → List (PhysicalSend G I F) → Local F V I → Prop
  | stop : PhysicalRun l [] l
  | send : s.row ∈ l s.dart.fst →
      PhysicalRun (receive l (s.tolled (fun _ => 0))) ss z →
      PhysicalRun l (s::ss) z

theorem PhysicalRun.with_tolls (w : Link G → Nat)
    {l z : Local F V I} {steps : List (PhysicalSend G I F)}
    (run : PhysicalRun l steps z) :
    CoeffRun l (physicalPrice w steps) z := by
  induction run with
  | stop => exact .stop
  | send hs _ ih => exact .send hs ih

theorem tape_price_sum (w : Link G → Nat) (s : List (PhysicalSend G I F)) :
    ((physicalPrice w s).map Send.price).sum = ((wireLedger s).map w).sum := by
  simp [physicalPrice,wireLedger,List.map_map,Function.comp_def,PhysicalSend.tolled]

/-- Port of Appendix A's embedding conclusion; no route feasibility or
converse principle is assumed by this structural hypothesis. -/
def Embeddings (F : Type*) [Field F] (G : SimpleGraph V) : Prop :=
  ∀ w : Link G → Nat, ∃ n, ∃ U : V → Submodule (InfiniteExtension F)
      ((Fin n × Bool) → InfiniteExtension F),
    (∀ v, Module.finrank (InfiniteExtension F) (U v) = n) ∧
    ∀ u v, Subspaces.distance n (U u) (U v) = distance G (fun e => 2*w e) u v

variable [Fintype (Link G)]

/-- A certificate-level network code over ANY field yields the genuine
nonnegative integer toll inequality on its original shared physical graph. -/
theorem priced_physical_execution (hconn : G.Connected) (embedding : Embeddings F G)
    (src dst : I → V) (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decodes : ∀ i, row (K:=F) i ∈ z (dst i))
    (w : Link G → Nat) :
    (∑ i, distance G w (src i) (dst i)) ≤ ∑ e, w e * visits e (wireLedger steps) := by
  obtain ⟨n,U,hr,he⟩ := embedding w
  let w' : Link G → Nat := fun e => 2 * w e
  have price (s : Send F V I) (hs : s ∈ physicalPrice w' steps) :
      Subspaces.distance n (U s.src) (U s.dst) ≤ s.price := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [he]
    exact distance_le_link w' t.dart
  have h := any_field_price U n hr src dst (physicalPrice w' steps) z
    (run.with_tolls w') decodes price
  simp_rw [he] at h
  have hdist (a b : V) : distance G (fun e => 2 * w e) a b =
      2 * distance G w a b := distance_scale w 2 (hconn a b)
  simp_rw [hdist] at h
  rw [tape_price_sum, ← sum_visits_price] at h
  simp only [w',Nat.mul_assoc, ← Finset.mul_sum] at h
  omega

/-- Actual fractional routing with the original capacity of each physical
edge and any decoder which is zero-error on the reached linear rows. -/
theorem route_physical_execution [Fintype V] (hconn : G.Connected)
    (embedding : Embeddings F G) (src dst : I → V)
    (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i (x y : I → F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) →
      x i = y i)
    (cap : Link G → Nat) (budget : ∀ e, visits e (wireLedger steps) ≤ cap e) :
    ∃ (B : Type) (_ : Fintype B) (p : B → ℝ) (routes : B → RouteAssignment G src dst),
      (∀ β, 0 ≤ p β) ∧ ∑ β, p β = 1 ∧
      ∀ e, ∑ β, p β * (routeLoad src dst (routes β) e : ℝ) ≤ (cap e : ℝ) := by
  apply exists_fractional_graph_routing hconn src dst cap
  intro w
  refine (priced_physical_execution hconn embedding src dst steps z run
    (decoded_rows dst decode) w).trans ?_
  exact Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left (w e) (budget e)

#print axioms PhysicalRun.with_tolls
#print axioms priced_physical_execution
#print axioms route_physical_execution
end WidthTwoV2.CodedToRouting


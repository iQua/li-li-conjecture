import RoutingMetric
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.OfFn

/-!
# Ordinary finite-graph path routing and the UWalk interface

Simple paths keep every physical edge identity, including parallel channels.
Every finite undirected walk admits cycle erasure with no increase in any
edge's traversal count. The type of all simple paths is finite, so arbitrary
real weights on all of them fit the existing fractional-routing theorem.
-/

namespace LiLi.RoutingMetric

open LiLi.RoutingMetric

variable {V E : Type*} {tail head : E → V}

namespace UWalk

def support {u v : V} : UWalk tail head u v → List V
  | .nil u => [u]
  | .forward e p => tail e :: support p
  | .backward e p => head e :: support p

def code {u v : V} : UWalk tail head u v → List (E × Bool)
  | .nil _ => []
  | .forward e p => (e, true) :: code p
  | .backward e p => (e, false) :: code p

theorem support_length {u v : V} (p : UWalk tail head u v) :
    p.support.length = p.hops + 1 := by
  induction p with
  | nil => rfl
  | forward e p ih => simp [support, UWalk.hops, ih]; omega
  | backward e p ih => simp [support, UWalk.hops, ih]; omega

theorem code_length {u v : V} (p : UWalk tail head u v) : p.code.length = p.hops := by
  induction p <;> simp_all [code, UWalk.hops, Nat.add_comm]

/-- A vertex occurrence determines an actual suffix, retaining original edge identities. -/
theorem suffix_of_mem [DecidableEq E] {u v : V} (p : UWalk tail head u v)
    (w : V) (hw : w ∈ p.support) :
    ∃ q : UWalk tail head w v, q.support.Sublist p.support ∧
      ∀ e, q.edgeUsage e ≤ p.edgeUsage e := by
  induction p generalizing w with
  | nil u =>
      simp only [support, List.mem_singleton] at hw
      subst w
      exact ⟨.nil u, List.Sublist.refl _, fun _ => le_rfl⟩
  | forward e p ih =>
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact ⟨.forward e p, List.Sublist.refl _, fun _ => le_rfl⟩
      · obtain ⟨q,hq,husage⟩ := ih w hw
        refine ⟨q, hq.cons _, ?_⟩
        intro f
        exact (husage f).trans (by simp [UWalk.edgeUsage, UWalk.marks])
  | backward e p ih =>
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact ⟨.backward e p, List.Sublist.refl _, fun _ => le_rfl⟩
      · obtain ⟨q,hq,husage⟩ := ih w hw
        refine ⟨q, hq.cons _, ?_⟩
        intro f
        exact (husage f).trans (by simp [UWalk.edgeUsage, UWalk.marks])

/-- Genuine cycle erasure on an edge-labelled multigraph: no per-edge load rises. -/
theorem exists_simple_reduction [DecidableEq V] [DecidableEq E]
    {u v : V} (p : UWalk tail head u v) :
    ∃ q : UWalk tail head u v, q.support.Nodup ∧
      ∀ e, q.edgeUsage e ≤ p.edgeUsage e := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [support], fun _ => le_rfl⟩
  | forward e p ih =>
      obtain ⟨q,hq,husage⟩ := ih
      by_cases hmem : tail e ∈ q.support
      · obtain ⟨r,hr,hrusage⟩ := suffix_of_mem q (tail e) hmem
        refine ⟨r, hr.nodup hq, ?_⟩
        intro f
        exact (hrusage f).trans ((husage f).trans (by simp [UWalk.edgeUsage, UWalk.marks]))
      · refine ⟨.forward e q, List.nodup_cons.mpr ⟨hmem,hq⟩, ?_⟩
        intro f
        simpa only [UWalk.edgeUsage, UWalk.marks] using
          Nat.add_le_add_left (husage f) (if e = f then 1 else 0)
  | backward e p ih =>
      obtain ⟨q,hq,husage⟩ := ih
      by_cases hmem : head e ∈ q.support
      · obtain ⟨r,hr,hrusage⟩ := suffix_of_mem q (head e) hmem
        refine ⟨r, hr.nodup hq, ?_⟩
        intro f
        exact (hrusage f).trans ((husage f).trans (by simp [UWalk.edgeUsage, UWalk.marks]))
      · refine ⟨.backward e q, List.nodup_cons.mpr ⟨hmem,hq⟩, ?_⟩
        intro f
        simpa only [UWalk.edgeUsage, UWalk.marks] using
          Nat.add_le_add_left (husage f) (if e = f then 1 else 0)

/-- The starting vertex and signed edge list determine the complete dependent walk. -/
theorem code_determines_walk {u v : V} (p : UWalk tail head u v) :
    ∀ {u' v' : V} (q : UWalk tail head u' v'), u = u' → p.code = q.code →
      v = v' ∧ HEq p q := by
  induction p with
  | nil u =>
      intro u' v' q hu hcode
      cases q with
      | nil w => cases hu; exact ⟨rfl,HEq.rfl⟩
      | forward e q => simp [code] at hcode
      | backward e q => simp [code] at hcode
  | forward e p ih =>
      intro u' v' q hu hcode
      cases q with
      | nil _ => simp [code] at hcode
      | forward f q =>
          simp only [code, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hcode
          obtain ⟨rfl,hcode⟩ := hcode
          obtain ⟨rfl,hp⟩ := ih q rfl hcode
          cases eq_of_heq hp
          exact ⟨rfl,HEq.rfl⟩
      | backward f q => simp [code] at hcode
  | backward e p ih =>
      intro u' v' q hu hcode
      cases q with
      | nil _ => simp [code] at hcode
      | forward f q => simp [code] at hcode
      | backward f q =>
          simp only [code, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hcode
          obtain ⟨rfl,hcode⟩ := hcode
          obtain ⟨rfl,hp⟩ := ih q rfl hcode
          cases eq_of_heq hp
          exact ⟨rfl,HEq.rfl⟩

theorem code_injective {u v : V} :
    Function.Injective (code : UWalk tail head u v → List (E × Bool)) := by
  intro p q h
  exact eq_of_heq (code_determines_walk p q rfl h).2

end UWalk

end LiLi.RoutingMetric

namespace LiLi.PathCompleteness
open LiLi.RoutingMetric
variable {V E : Type*} {tail head : E → V}

abbrev SimplePath (tail head : E → V) (u v : V) :=
  {p : UWalk tail head u v // p.support.Nodup}

noncomputable def eraseCycles [DecidableEq V] [DecidableEq E]
    {u v : V} (p : UWalk tail head u v) : SimplePath tail head u v :=
  ⟨Classical.choose p.exists_simple_reduction,
    (Classical.choose_spec p.exists_simple_reduction).1⟩

theorem eraseCycles_usage [DecidableEq V] [DecidableEq E]
    {u v : V} (p : UWalk tail head u v) (e : E) :
    (eraseCycles p).val.edgeUsage e ≤ p.edgeUsage e :=
  (Classical.choose_spec p.exists_simple_reduction).2 e

section FinitePaths
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem simple_hops_bound {u v : V} (p : SimplePath tail head u v) :
    p.val.hops < Fintype.card V := by
  have h := List.Nodup.length_le_card p.property
  rw [UWalk.support_length] at h
  omega

abbrev BoundedEdgeWord (E : Type*) (n : ℕ) := (m : Fin (n + 1)) × (Fin m.val → E × Bool)

noncomputable def simplePathEncoding {u v : V} (p : SimplePath tail head u v) :
    BoundedEdgeWord E (Fintype.card V) :=
  ⟨⟨p.val.code.length, by rw [UWalk.code_length]; have := simple_hops_bound p; omega⟩,
    fun i => p.val.code[i]⟩

theorem simplePathEncoding_injective {u v : V} :
    Function.Injective (simplePathEncoding : SimplePath tail head u v →
      BoundedEdgeWord E (Fintype.card V)) := by
  intro p q h
  apply Subtype.ext
  apply UWalk.code_injective
  have hh := congrArg (fun w : BoundedEdgeWord E (Fintype.card V) => List.ofFn w.2) h
  simpa [simplePathEncoding, List.ofFn_getElem] using hh

noncomputable instance simplePathFintype (u v : V) : Fintype (SimplePath tail head u v) :=
  Fintype.ofInjective simplePathEncoding simplePathEncoding_injective

variable {I : Type*} [Fintype I]

/-- Weak duality over the complete finite set of all simple undirected paths.
Path weights are arbitrary nonnegative real numbers; edge identities and both
traversal orientations use one shared capacity constraint. -/
theorem all_simple_paths_duality (source sink : I → V)
    (flow : ∀ i, SimplePath tail head (source i) (sink i) → ℝ)
    (ell : E → ℤ) (capacity : E → ℝ) (dist : I → ℝ) (r : ℝ)
    (hflow : ∀ i p, 0 ≤ flow i p)
    (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
    (hdemand : ∀ i, r ≤ ∑ p, flow i p)
    (hpath : ∀ i (p : SimplePath tail head (source i) (sink i)),
      dist i ≤ (p.val.length ell : ℝ))
    (hcapacity : ∀ e, (∑ i, ∑ p, flow i p * (p.val.edgeUsage e : ℝ)) ≤ capacity e) :
    r * (∑ i, dist i) ≤ ∑ e, (ell e : ℝ) * capacity e := by
  exact undirected_fractional_duality tail head source sink
    (fun i => SimplePath tail head (source i) (sink i)) (fun _ p => p.val)
    flow ell capacity dist r hflow hell hdist hdemand hpath hcapacity

/-- Ordinary common-rate fractional path routing on a finite undirected
edge-labelled graph. There is one capacity budget per physical edge. -/
def FractionalFeasible (source sink : I → V) (capacity : E → ℝ) (r : ℝ) : Prop :=
  ∃ flow : ∀ i, SimplePath tail head (source i) (sink i) → ℝ,
    (∀ i p, 0 ≤ flow i p) ∧
    (∀ i, r ≤ ∑ p, flow i p) ∧
    (∀ e, (∑ i, ∑ p, flow i p * (p.val.edgeUsage e : ℝ)) ≤ capacity e)

theorem fractionalFeasible_metric_bound (source sink : I → V)
    (ell : E → ℤ) (capacity : E → ℝ) (dist : I → ℝ) (r : ℝ)
    (hell : ∀ e, 0 ≤ ell e) (hdist : ∀ i, 0 ≤ dist i)
    (hpath : ∀ i (p : SimplePath tail head (source i) (sink i)),
      dist i ≤ (p.val.length ell : ℝ))
    (hfeasible : FractionalFeasible (tail := tail) (head := head) source sink capacity r) :
    r * (∑ i, dist i) ≤ ∑ e, (ell e : ℝ) * capacity e := by
  obtain ⟨flow,hflow,hdemand,hcapacity⟩ := hfeasible
  exact all_simple_paths_duality source sink flow ell capacity dist r
    hflow hell hdist hdemand hpath hcapacity

/-- Any finite family of ordinary undirected walks can be converted to weights
on all simple paths, preserving each demand's total flow and decreasing every
physical edge load. Duplicate reduced paths are aggregated, not counted twice. -/
theorem canonicalize_walk_routing (source sink : I → V)
    (P : I → Type*) [∀ i, Fintype (P i)]
    (route : ∀ i, P i → UWalk tail head (source i) (sink i))
    (flow : ∀ i, P i → ℝ) (hflow : ∀ i p, 0 ≤ flow i p) :
    ∃ canonical : ∀ i, SimplePath tail head (source i) (sink i) → ℝ,
      (∀ i q, 0 ≤ canonical i q) ∧
      (∀ i, (∑ q, canonical i q) = ∑ p, flow i p) ∧
      (∀ e, (∑ i, ∑ q, canonical i q * (q.val.edgeUsage e : ℝ)) ≤
        ∑ i, ∑ p, flow i p * ((route i p).edgeUsage e : ℝ)) := by
  classical
  let canonical : ∀ i, SimplePath tail head (source i) (sink i) → ℝ :=
    fun i q => ∑ p, if eraseCycles (route i p) = q then flow i p else 0
  refine ⟨canonical, ?_, ?_, ?_⟩
  · intro i q
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [hflow]
  · intro i
    dsimp [canonical]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    simp
  · intro e
    apply Finset.sum_le_sum
    intro i _
    have heq : (∑ q, canonical i q * (q.val.edgeUsage e : ℝ)) =
        ∑ p, flow i p * ((eraseCycles (route i p)).val.edgeUsage e : ℝ) := by
      simp only [canonical, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp [ite_mul]
    rw [heq]
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_left _ (hflow i p)
    exact_mod_cast eraseCycles_usage (route i p) e

end FinitePaths

#print axioms UWalk.exists_simple_reduction
#print axioms simplePathFintype
#print axioms all_simple_paths_duality
#print axioms canonicalize_walk_routing
#print axioms fractionalFeasible_metric_bound

end LiLi.PathCompleteness

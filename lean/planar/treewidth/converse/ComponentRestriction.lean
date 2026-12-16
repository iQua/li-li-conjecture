import Components

namespace WidthTwoV2.ComponentRestriction

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget WidthTwoV2.ScalarExtension
open WidthTwoV2.CodedToRouting WidthTwoV2.Components
open FractionalRouting.GraphMetric
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {F : Type*} {V I : Type} [Field F] {G : SimpleGraph V}
variable [DecidableEq I] [DecidableEq V] [Fintype I]

/-- An external input is renamed to a trivial local demand at a fixed
vertex. This only enlarges the restricted code's local information. -/
def place (c : G.ConnectedComponent) (v : V) : c :=
  if h : v ∈ c then ⟨v,h⟩ else Classical.choice c.connected_toSimpleGraph.nonempty

theorem place_in (c : G.ConnectedComponent) (v : V) (h : v ∈ c) :
    place c v = ⟨v,h⟩ := dite_eq_left h

theorem place_out (c : G.ConnectedComponent) (v : V) (h : v ∉ c) :
    place c v = Classical.choice c.connected_toSimpleGraph.nonempty := dite_eq_right h

theorem place_self (c : G.ConnectedComponent) (x : c) :
    place c (x : V) = x := by
  exact place_in c _ x.property

def subSend (c : G.ConnectedComponent) (s : PhysicalSend G I F) (h : s.dart.fst ∈ c) :
    PhysicalSend c.toSimpleGraph I F :=
  ⟨⟨(⟨s.dart.fst,h⟩,⟨s.dart.snd,c.mem_supp_of_adj_mem_supp h s.dart.adj⟩),s.dart.adj⟩,s.row⟩

def filterOp (c : G.ConnectedComponent) (s : PhysicalSend G I F) :=
  if h : s.dart.fst ∈ c then some (subSend c s h) else none

def restrictSteps (c : G.ConnectedComponent) (steps : List (PhysicalSend G I F)) :=
  steps.filterMap (filterOp c)

theorem initial_restrict (c : G.ConnectedComponent) (src : I→V) (v : c) :
    start (K:=F) src v.val ≤ start (K:=F) (place c ∘ src) v := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i, by simpa [Function.comp_def,show src i = (v : V) from hi] using place_self c v, rfl⟩

theorem receive_mono {H : SimpleGraph V} (l : Local F V I) (s : PhysicalSend H I F) (v : V) :
    l v ≤ (receive l (s.tolled (fun _ => 0))) v := by
  by_cases h : v=s.dart.snd
  · simp only [receive,PhysicalSend.tolled,h,ite_true]
    exact le_sup_left
  · simp [receive,PhysicalSend.tolled,h]

theorem run_mono {H : SimpleGraph V} {l z : Local F V I} {steps : List (PhysicalSend H I F)}
    (run : PhysicalRun l steps z) (v : V) : l v ≤ z v := by
  induction run with
  | stop => exact le_rfl
  | @send l ss z s _ _ ih => exact (receive_mono l s v).trans ih

theorem restrict_run (c : G.ConnectedComponent) {l z : Local F V I}
    {steps : List (PhysicalSend G I F)} (run : PhysicalRun l steps z) :
    ∀ m : Local F c I, (∀ v : c, l v.val ≤ m v) →
      ∃ out, PhysicalRun m (restrictSteps c steps) out ∧
        ∀ v : c, z v.val ≤ out v := by
  induction run with
  | stop =>
    intro m hm
    exact ⟨m,.stop,hm⟩
  | @send l ss z s hrow _ ih =>
    intro m hm
    by_cases h : s.dart.fst ∈ c
    · let t := subSend c s h
      have available : t.row ∈ m t.dart.fst := hm ⟨s.dart.fst,h⟩ hrow
      let m' := receive m (t.tolled (fun _ => 0))
      have after (v : c) : (receive l (s.tolled (fun _ => 0))) v.val ≤ m' v := by
        by_cases hv : v.val = s.dart.snd
        · have ht : v=t.dart.snd := Subtype.ext hv
          change (if v.val=s.dart.snd then l v.val ⊔ Submodule.span F {s.row} else l v.val) ≤
            (if v=t.dart.snd then m v ⊔ Submodule.span F {t.row} else m v)
          rw [ite_eq_left hv,ite_eq_left ht]
          exact sup_le (le_sup_of_le_left (hm v)) le_sup_right
        · have ht : v≠t.dart.snd := fun eq => hv (congrArg Subtype.val eq)
          simpa only [receive,PhysicalSend.tolled,hv,ht,ite_false,m'] using hm v
      obtain ⟨out,hout,hpres⟩ := ih m' after
      refine ⟨out,?_,hpres⟩
      change PhysicalRun m (List.filterMap (filterOp c) (s::ss)) out
      rw [List.filterMap_cons,filterOp,dite_eq_left h]
      exact PhysicalRun.send available hout
    · have hdest : s.dart.snd ∉ c := fun hh => h ((c.mem_supp_congr_adj s.dart.adj).mpr hh)
      have after (v : c) : (receive l (s.tolled (fun _ => 0))) v.val ≤ m v := by
        have hv : v.val ≠ s.dart.snd := fun eq => hdest (eq ▸ v.property)
        simpa only [receive,PhysicalSend.tolled,hv,ite_false] using hm v
      obtain ⟨out,hout,hpres⟩ := ih m after
      refine ⟨out,?_,hpres⟩
      change PhysicalRun m (List.filterMap (filterOp c) (s::ss)) out
      rw [List.filterMap_cons,filterOp,dite_eq_right h]
      exact hout

theorem local_execution (c : G.ConnectedComponent) (src dst : I→V)
    (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decodes : ∀ i, row (K:=F) i ∈ z (dst i)) :
    ∃ z' : Local F c I,
      PhysicalRun (start (K:=F) (place c ∘ src)) (restrictSteps c steps) z' ∧
      (∀ i, row (K:=F) i ∈ z' (place c (dst i))) := by
  obtain ⟨out,hout,hpres⟩ :=
    restrict_run c run (start (K:=F) (place c ∘ src)) (initial_restrict c src)
  refine ⟨out,hout,?_⟩
  intro i
  by_cases h : dst i ∈ c
  · rw [place_in _ _ h]
    exact hpres ⟨dst i,h⟩ (decodes i)
  · have hr := ConnectedComponent.sound (decoded_demands_reachable src dst steps z run decodes i)
    have hn : src i ∉ c := fun hs => h (hr.symm.trans hs)
    have hp : place c (src i) = place c (dst i) := (place_out c _ hn).trans (place_out c _ h).symm
    have available : row (K:=F) i ∈ start (K:=F) (place c ∘ src) (place c (dst i)) :=
      Submodule.subset_span ⟨i,hp,rfl⟩
    exact run_mono hout _ available

#print axioms restrict_run
#print axioms local_execution

end
end WidthTwoV2.ComponentRestriction


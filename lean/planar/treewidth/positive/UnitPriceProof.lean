import UnitDataData
import UnitRouting
import UnitWidthEdgesAll
import UnitWidthSlotsAll

namespace ThreeFansUnit.Bipartite374
open PlanarV2

set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

private theorem core_edges_eq : G3Edges = ThreeFans.Joined.data.links.map (fun e => (e.u,e.v)) := by
  decide +kernel

private theorem oldlink (a b : Fin 27) (h : G3 a b = true) :
    ThreeFans.port a.val b.val ∈ ThreeFans.Joined.data.keyList := by
  unfold G3 graphOf at h
  rw [core_edges_eq] at h
  obtain ⟨ab,hm,hh⟩ := List.any_eq_true.mp h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  have he' : ThreeFans.edgeKey e ∈ ThreeFans.Joined.data.keyList := List.mem_map.mpr ⟨e,he,rfl⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
  rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa only [ThreeFans.edgeKey,hu,hv] using he'
  · simpa only [ThreeFans.edgeKey,hu,hv,ThreeFans.port,Nat.min_comm,Nat.max_comm] using he'

private theorem oldmetric (r a b : Fin 27) (h : G3 a b = true) :
    metric r.val a.val ≤ metric r.val b.val + 1 ∧ metric r.val b.val ≤ metric r.val a.val + 1 := by
  have hx := oldlink a b h
  exact ⟨ThreeFans.Joined.data.step_bound ThreeFans.Joined.prices r.val b.val a.val r.isLt
      (by simpa only [ThreeFans.port,Nat.min_comm,Nat.max_comm] using hx),
    ThreeFans.Joined.data.step_bound ThreeFans.Joined.prices r.val a.val b.val r.isLt hx⟩

private theorem one_list {A : Type} (xs : List A) (h : xs.length = 1) : ∃ a, xs=[a] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,rfl⟩
    | cons b xs => simp at h

private theorem two_list {A : Type} (xs : List A) (h : xs.length = 2) : ∃ a b, xs=[a,b] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    have hh : xs.length=1 := by simp at h; omega
    obtain ⟨b,rfl⟩ := one_list xs hh
    exact ⟨a,b,rfl⟩

private theorem mid_arith (x y z : Nat)
    (h : x ≤ y+1 ∧ y ≤ x+1) (hz : z=x ∨ z=y) :
    2*z ≤ (2*min x y + 1)+1 ∧ 2*min x y + 1 ≤ 2*z+1 := by
  rcases hz with rfl | rfl
  · omega
  · omega

private theorem port_cost (s a b : Nat) (ok : endFits a b = true) :
    data.stepTest s (port a b) = true := by
  simp only [endFits,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h27,h374⟩,hm⟩ := ok
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp hm
  simp only [beq_iff_eq] at he
  have ha : a < 27 := by rw [←he]; exact v.isLt
  have hsort : port a b = (a,b) := by
    have h : a≤b := by omega
    simp [port,Nat.min_eq_left h,Nat.max_eq_right h]
  rw [hsort]
  have len : (liftedneighbors (b-27)).length = if b-27<227 then 2 else 1 :=
    (allSlotsFit (b-27) (by omega)).2.1
  by_cases hs : 254 ≤ s ∧ s < 314
  · let r := rootOwner s
    have ha0 : data.level s a = 2 * metric r.val a := by
      simp [Network.level,data,potentials,hs,ha,r]
    by_cases hb : b<254
    · have hj : b-27<227 := by omega
      have ll : (liftedneighbors (b-27)).length = 2 := by simpa [hj] using len
      obtain ⟨x,y,e⟩ := two_list _ ll
      have hc := (allSlotsFit (b-27) (by omega)).2.2.2
      have hl : G3 x y = true := by simpa [hj,e] using hc
      have hv2 : v=x ∨ v=y := by simpa [e] using hv
      have hb2 : data.level s b = 2 * min (metric r.val x.val) (metric r.val y.val) + 1 := by
        simp [Network.level,data,potentials,hs,(show ¬b<27 by omega),e,r]
      have hw : data.weight (a,b)=1 := by
        simp [Network.weight,Network.paid,data,(show a<254 by omega),hb]
      have hz : metric r.val a = metric r.val x.val ∨ metric r.val a = metric r.val y.val := by
        rcases hv2 with h | h
        · exact Or.inl (by rw [←he,h])
        · exact Or.inr (by rw [←he,h])
      rw [Network.stepTest,decide_eq_true_eq,ha0,hb2,hw]
      exact mid_arith _ _ _ (oldmetric r x y hl) hz
    · have hj : ¬b-27<227 := by omega
      have ll : (liftedneighbors (b-27)).length = 1 := by simpa [hj] using len
      obtain ⟨x,e⟩ := one_list _ ll
      have hv2 : v=x := by simpa [e] using hv
      have hx : x.val=a := by simpa only [hv2] using he
      have hb2 : data.level s b = 2 * metric r.val a := by
        simp [Network.level,data,potentials,hs,(show ¬b<27 by omega),e,r,hx]
      have hw : data.weight (a,b)=0 := by
        simp [Network.weight,Network.paid,data,hb]
      rw [Network.stepTest,decide_eq_true_eq,ha0,hb2,hw]
      omega
  · have hz (v : Nat) : data.level s v=0 := by
      simp [Network.level,data,potentials,hs]
    rw [Network.stepTest,decide_eq_true_eq,hz,hz]
    omega

theorem all_price_steps : (List.range data.sites).all
     (fun s => data.keyList.all (data.stepTest s)) = true := by
  apply List.all_eq_true.mpr
  intro s _
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have h : edgeFits e = true := List.all_eq_true.mp edgesFit e he
  simp only [edgeFits,Bool.or_eq_true] at h
  rcases h with h | h
  · exact port_cost s e.u e.v h
  · simpa [edgeKey,port,Nat.min_comm,Nat.max_comm] using port_cost s e.v e.u h

#print axioms all_price_steps

private def uniqueFrom (seen : Std.TreeSet Nat) : List Nat → Bool
  | [] => true
  | a::xs => !seen.contains a && uniqueFrom (seen.insert a) xs

private theorem uniqueFrom_sound (l : List Nat) (seen : Std.TreeSet Nat)
    (h : uniqueFrom seen l = true) :
    l.Nodup ∧ ∀ a ∈ l, seen.contains a = false := by
  induction l generalizing seen with
  | nil => simp
  | cons a l ih =>
    simp only [uniqueFrom,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨no,old⟩ := ih (seen.insert a) h.2
    have hn : a ∉ l := by
      intro hm
      have z := old a hm
      simp [Std.TreeSet.contains_insert] at z
    refine ⟨List.nodup_cons.mpr ⟨hn,no⟩,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with e | e
    · subst b; exact h.1
    · have z := old b e
      simp only [Std.TreeSet.contains_insert,Bool.or_eq_false_iff] at z
      exact z.2

private theorem nodup_of_map {A B : Type} (f : A → B) (l : List A)
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hh := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => hh.1 (List.mem_map.mpr ⟨a,hm,rfl⟩),ih hh.2⟩

theorem simple_ports : data.keyList.Nodup := by
  let ks := data.keyList.map (fun p => 374 * p.1 + p.2)
  have hs : uniqueFrom ∅ ks = true := by decide +kernel
  exact nodup_of_map _ _ (uniqueFrom_sound ks ∅ hs).1

theorem prices : data.PriceChecks := by
  refine ⟨all_price_steps,?_,?_,?_,?_,simple_ports⟩ <;> decide +kernel

#print axioms prices

end ThreeFansUnit.Bipartite374

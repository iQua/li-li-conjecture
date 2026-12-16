import UnitCertTerminals
import UnitMatching

namespace ThreeFansUnit.Bipartite374

set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

abbrev Ledger := Std.TreeMap Nat Nat

def bump (m : Ledger) (kv : Nat×Nat) : Ledger :=
  m.insert kv.1 (m.getD kv.1 0 + kv.2)

def tally (xs : List (Nat×Nat)) : Ledger := xs.foldl bump ∅

def hits (k : Nat) : List (Nat×Nat) → Nat
  | [] => 0
  | (a,b)::xs => (if k=a then b else 0) + hits k xs

private theorem tally_acc (xs : List (Nat×Nat)) (m : Ledger) (k : Nat) :
    (xs.foldl bump m).getD k 0 = m.getD k 0 + hits k xs := by
  induction xs generalizing m with
  | nil => simp [hits]
  | cons x xs ih =>
    rcases x with ⟨a,v⟩
    rw [List.foldl_cons,ih]
    by_cases h : a=k
    · subst a
      simp [bump,Std.TreeMap.getD_insert_self,hits,Nat.add_assoc]
    · have h' : k ≠ a := Ne.symm h
      simp [bump,Std.TreeMap.getD_insert,h,h',hits]

private theorem tally_get (xs : List (Nat×Nat)) (k : Nat) :
    (tally xs).getD k 0 = hits k xs := by
  rw [tally,tally_acc,Std.TreeMap.getD_emptyc,Nat.zero_add]

private theorem hits_append (k : Nat) (xs ys : List (Nat×Nat)) :
    hits k (xs++ys) = hits k xs + hits k ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    simp [hits,ih,Nat.add_assoc]

private theorem hits_pos (xs : List (Nat×Nat)) {k b : Nat}
    (h : (k,b) ∈ xs) (hb : 0 < b) : 0 < hits k xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨j,c⟩
    rcases List.mem_cons.mp h with hs | hs
    · cases hs
      simp [hits]
      omega
    · have := ih hs
      simp only [hits]
      omega

private theorem present_of_positive (m : Ledger) (k : Nat) (h : 0 < m.getD k 0) :
    (k,m.getD k 0) ∈ m.toList := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  rw [Std.TreeMap.getD_eq_getD_getElem?] at *
  cases hq : m[k]? with
  | none => simp [hq] at h
  | some x => simp

private theorem get_of_pair (m : Ledger) {k b : Nat} (h : (k,b) ∈ m.toList) :
    m.getD k 0 = b := by
  rw [Std.TreeMap.getD_eq_getD_getElem?,
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h]
  rfl

def packed (k : Port) : Nat := k.1 * 374 + k.2
private theorem packed_inj (a b : Port) (ha : a.2 < 374) (hb : b.2 < 374)
    (h : packed a = packed b) : a=b := by
  rcases a with ⟨ax,ay⟩
  rcases b with ⟨bx,byy⟩
  simp only [packed] at h
  have e₀ : ax=bx := by omega
  have e₁ : ay=byy := by omega
  simp [e₀,e₁]

def shipKeys (p : Shipment Nat) := (p.trace data).map fun k => (packed k,p.mass)
def traffic := data.matching.flatMap shipKeys
def submitted := data.matching.map fun p => (p.k,p.mass)
def graphKeys := Std.TreeSet.ofList (data.keyList.map packed)

private theorem per_demand (ps : List (Shipment Nat)) (i : Nat) :
    hits i (ps.map (fun p => (p.k,p.mass))) = whole.served ps i := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,hits,Amounts.served,Amounts.cons]
    have h := ih
    unfold Amounts.served at h
    rw [h]
    rfl

private theorem count_packed (xs : List Port) (k : Port) :
    xs.count k ≤ (xs.map packed).count (packed k) := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    rw [List.map_cons,List.count_cons,List.count_cons]
    by_cases e : t=k
    · subst t
      simp [Nat.add_le_add_right ih]
    · simp only [beq_iff_eq,e,ite_false,Nat.add_zero]
      omega

private theorem hits_wire (xs : List Port) (k w : Nat) :
    hits k (xs.map fun p => (packed p,w)) = ((xs.map packed).count k) * w := by
  induction xs with
  | nil => simp [hits]
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,hits,List.count_cons,ih]
    by_cases h : packed p=k
    · have ha : k=packed p := h.symm
      simp [ha,Nat.add_mul,Nat.add_comm]
    · have ha : k≠packed p := Ne.symm h
      simp [h,ha]

private theorem used_le_hits (ps : List (Shipment Nat)) (k : Port) :
   whole.used data ps k ≤ hits (packed k) (ps.flatMap shipKeys) := by
  induction ps with
  | nil => simp [Amounts.used,Amounts.total,hits,whole]
  | cons p ps ih =>
    simp only [List.flatMap_cons,hits_append]
    unfold shipKeys
    rw [hits_wire]
    unfold Amounts.used at *
    rw [Amounts.cons,whole_copies]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (count_packed _ _)) ih

def validPathShape (p : Shipment Nat) : Bool :=
  decide (0 < p.mass ∧ p.k < data.inputs ∧ Network.lastSite (data.demand p.k).src p.tail = (data.demand p.k).dst) &&
    (p.trace data).all (fun k => decide (k.2 < 374))

def subKeys : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a=b then subKeys as bs else subKeys (a::as) bs

private theorem subKeys_sound (xs ys : List Nat) (h : subKeys xs ys=true) :
    ∀ k ∈ xs, k ∈ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a as => simp [subKeys] at h
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons a as =>
      intro k hk
      by_cases e : a=b
      · subst b
        simp [subKeys] at h
        rcases List.mem_cons.mp hk with q | q
        · exact List.mem_cons.mpr (Or.inl q)
        · exact List.mem_cons.mpr (Or.inr (ih as h k q))
      · have hc : subKeys (a::as) bs=true := by simpa [subKeys,e] using h
        exact List.mem_cons.mpr (Or.inr (ih (a::as) hc k hk))

structure FlowLedgerChecks : Prop where
  shape : data.matching.all validPathShape = true
  edge_indices : data.keyList.all (fun k => decide (k.2 < 374)) = true
  ledger_wires : (tally traffic).toList.all (fun q => decide (q.2 ≤ data.cost)) = true
  ledger_keys : subKeys ((tally traffic).toList.map Prod.fst) graphKeys.toList = true
  ledger_roster : (tally submitted).toList.map Prod.fst = data.ids
  ledger_demand : (tally submitted).toList.all (fun q => decide (q.2 = data.paidSlots)) = true

private theorem port_legal (H : FlowLedgerChecks) (p : Shipment Nat) (hp : p ∈ data.matching) (k : Port)
    (hk : k ∈ p.trace data) (hm : 0 < p.mass) (hb : k.2 < 374) : k ∈ data.keyList := by
  have hl : (packed k,p.mass) ∈ traffic :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨k,hk,rfl⟩⟩
  have hh := hits_pos traffic hl hm
  have hp' := present_of_positive (tally traffic) (packed k) ((tally_get traffic (packed k)).symm ▸ hh)
  have hhkeys := subKeys_sound _ _ H.ledger_keys (packed k)
      (List.mem_map.mpr ⟨_,hp',rfl⟩)
  have hq : graphKeys.contains (packed k) = true := by
    rw [← Std.TreeSet.contains_toList,List.contains_iff_mem]
    exact hhkeys
  unfold graphKeys at hq
  rw [Std.TreeSet.contains_ofList,List.contains_iff_mem] at hq
  obtain ⟨a,ha,eqa⟩ := List.mem_map.mp hq
  have ab := of_decide_eq_true (List.all_eq_true.mp H.edge_indices a ha)
  exact packed_inj a k ab hb eqa ▸ ha

theorem exact_integer_matching (H : FlowLedgerChecks) : whole.feasible data data.matching data.paidSlots data.cost := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have h := List.all_eq_true.mp H.shape p hp
    simp only [validPathShape,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hi,he⟩,bt⟩ := h
    simp only [Shipment.valid,Network.legal,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hi,he⟩, List.all_eq_true.mpr (fun k hk => ?_)⟩
    exact decide_eq_true (port_legal H p hp k hk hm (of_decide_eq_true (List.all_eq_true.mp bt k hk)))
  · intro i hi
    rw [← H.ledger_roster] at hi
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hi
    rcases a with ⟨k,m⟩
    change k=i at he
    subst k
    have hv : m=data.paidSlots := of_decide_eq_true (List.all_eq_true.mp H.ledger_demand _ ha)
    have hh := get_of_pair (tally submitted) ha
    rw [tally_get,submitted,per_demand] at hh
    change data.paidSlots ≤ whole.served data.matching i
    rw [hh,hv]
    exact Nat.le_refl _
  · intro e he
    have hu := List.all_eq_true.mp unit_bipartite e he
    have cap : e.cap=1 := (of_decide_eq_true hu).1
    rw [whole_copies,cap,Nat.one_mul]
    have ht := used_le_hits data.matching (edgeKey e)
    change whole.used data data.matching (edgeKey e) ≤ data.cost
    apply Nat.le_trans ht
    change hits (packed (edgeKey e)) traffic ≤ data.cost
    rw [← tally_get]
    by_cases hp : 0 < (tally traffic).getD (packed (edgeKey e)) 0
    · have hm := present_of_positive _ _ hp
      exact of_decide_eq_true (List.all_eq_true.mp H.ledger_wires _ hm)
    · omega

#print axioms exact_integer_matching

end ThreeFansUnit.Bipartite374

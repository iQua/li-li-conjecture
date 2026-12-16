import BagRoot

namespace WidthTwoV2.BagRoot

def size (xs : List Bool) : Nat := tally id xs

def hamming (xs ys : List Bool) : Nat := pairDistance (xs.zip ys)

def pad (n : Nat) (xs : List Bool) : List Bool := xs ++ List.replicate n false

theorem tally_map {α β : Type} (f : α → β) (test : β → Bool) (xs : List α) :
    tally test (xs.map f) = tally (test ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally, ih, Function.comp_def]

theorem size_pad (n : Nat) (xs : List Bool) : size (pad n xs) = size xs := by
  simp [size,pad,tally_append,tally_replicate]

theorem hamming_self (xs : List Bool) : hamming xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simpa [hamming,pairDistance,List.zip,tally] using ih

theorem hamming_comm (xs ys : List Bool) : hamming xs ys = hamming ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          cases x <;> cases y <;>
            simp [hamming,pairDistance,List.zip,tally] at ih ⊢ <;>
            exact ih ys

theorem hamming_pad (xs ys : List Bool) (n : Nat) (h : xs.length = ys.length) :
    hamming (pad n xs) (pad n ys) = hamming xs ys := by
  unfold hamming pad
  rw [List.zip_append h,List.zip_replicate]
  simp [pairDistance,tally_append,tally_replicate]

theorem zip_maps_same {α β γ : Type} (f : α → β) (g : α → γ) (xs : List α) :
    (xs.map f).zip (xs.map g) = xs.map (fun x => (f x,g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.zip]

theorem xSize_zip (xs ys : List Bool) (h : xs.length = ys.length) :
    xSize (xs.zip ys) = size xs := by
  calc
    xSize (xs.zip ys) = size ((xs.zip ys).map Prod.fst) := by
      rw [size,tally_map]
      rfl
    _ = size xs := by rw [List.map_fst_zip (Nat.le_of_eq h)]

theorem ySize_zip (xs ys : List Bool) (h : xs.length = ys.length) :
    ySize (xs.zip ys) = size ys := by
  calc
    ySize (xs.zip ys) = size ((xs.zip ys).map Prod.snd) := by
      rw [size,tally_map]
      rfl
    _ = size ys := by rw [List.map_snd_zip (Nat.le_of_eq h.symm)]

theorem unpack_columns (cs : List Column) (xs ys : List Bool) (n : Nat)
    (h : xs.length = ys.length)
    (hp : cs.map (fun c => (c.x,c.y)) = xs.zip ys ++ List.replicate n (false,false)) :
    cs.map Column.x = pad n xs ∧ cs.map Column.y = pad n ys := by
  constructor
  · have := congrArg (List.map Prod.fst) hp
    simpa [pad, List.map_fst_zip (Nat.le_of_eq h), Function.comp_def] using this
  · have := congrArg (List.map Prod.snd) hp
    simpa [pad, List.map_snd_zip (Nat.le_of_eq h.symm), Function.comp_def] using this

theorem hamming_xz (cs : List Column) :
    hamming (cs.map Column.x) (cs.map Column.z) = xzDistance cs := by
  rw [hamming,zip_maps_same,pairDistance,tally_map]
  simp [xzDistance,Function.comp_def]

theorem hamming_yz (cs : List Column) :
    hamming (cs.map Column.y) (cs.map Column.z) = yzDistance cs := by
  rw [hamming,zip_maps_same,pairDistance,tally_map]
  simp [yzDistance,Function.comp_def]

-- A finite insertion order extracted from a rooted width-two decomposition.
-- Exactly the graph-to-order extraction remains separate from this API.
structure RootOrder (n : Nat) where
  d : Nat → Nat → Nat
  need : Nat → Nat → Prop
  x : Nat → Nat
  y : Nat → Nat
  self : ∀ v, d v v = 0
  symm : ∀ v w, d v w = d w v
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  even : ∀ a b, d a b % 2 = 0
  earlier : ∀ z, 0 < z → z < n → x z < z ∧ y z < z
  oldPair : ∀ z, 0 < z → z < n → x z = y z ∨ need (x z) (y z) ∨ need (y z) (x z)
  covers : ∀ a z, a < z → z < n → (need a z ∨ need z a) → a = x z ∨ a = y z
  geodesic : ∀ z, 0 < z → z < n → d 0 (x z) + d (x z) z = d 0 z

structure Bank {n : Nat} (o : RootOrder n) (k : Nat) where
  dim : Nat
  w : Nat → List Bool
  length : ∀ a, a < k → (w a).length = dim
  cardinal : ∀ a, a < k → size (w a) = o.d 0 a
  distance : ∀ a b, a < k → b < k → o.need a b → hamming (w a) (w b) = o.d a b

theorem realize_prefix {n : Nat} (o : RootOrder n) (k : Nat) (hk : k ≤ n) :
    Nonempty (Bank o k) := by
  induction k with
  | zero =>
      exact ⟨⟨0,fun _ => [], by omega, by omega, by omega⟩⟩
  | succ k ih =>
      by_cases hz : k = 0
      · subst k
        refine ⟨⟨0,fun _ => [],by intros; rfl,?_ ,?_⟩⟩
        · intro a ha
          have : a = 0 := by omega
          subst a
          simpa [size,tally] using (o.self 0).symm
        · intro a b ha hb _
          have : a = 0 := by omega
          have : b = 0 := by omega
          subst a
          subst b
          simpa [hamming,pairDistance,tally] using (o.self 0).symm
      · have hz' : 0<k := by omega
        have hkn : k < n := by omega
        obtain ⟨old⟩ := ih (by omega)
        let x := o.x k
        let y := o.y k
        obtain ⟨hx,hy⟩ := o.earlier k hz' hkn
        have hxlen := old.length x hx
        have hylen := old.length y hy
        have hsame : (old.w x).length = (old.w y).length := hxlen.trans hylen.symm
        let pairs := (old.w x).zip (old.w y)
        have px : xSize pairs = o.d 0 x := (xSize_zip _ _ hsame).trans (old.cardinal x hx)
        have py : ySize pairs = o.d 0 y := (ySize_zip _ _ hsame).trans (old.cardinal y hy)
        have pc : pairDistance pairs = o.d x y := by
          change hamming (old.w x) (old.w y) = o.d x y
          rcases o.oldPair k hz' hkn with h | h | h
          · change x = y at h
            rw [h,hamming_self,o.self]
          · exact old.distance x y hx hy h
          · rw [hamming_comm,o.symm x y]
            exact old.distance y x hy hx h
        have geod := o.geodesic k hz' hkn
        have short : xSize pairs + o.d x k ≤ ySize pairs + o.d y k := by
          rw [px,py]
          change o.d 0 x + o.d x k = o.d 0 k at geod
          rw [geod]
          exact o.triangle 0 y k
        obtain ⟨cs, cps, cz, cxz, cyz⟩ := extend_counts pairs (o.d x k) (o.d y k)
          (o.even _ _) (o.even _ _) (pc ▸ o.even x y)
          (by rw [pc, Nat.add_comm, ← o.symm y x]; exact o.triangle y x k)
          (by rw [pc]; have h:=o.triangle x k y; rwa [o.symm k y] at h)
          short
        let f := cs.length - pairs.length
        have clen : cs.length = old.dim + f := by
          have e := congrArg List.length cps
          simpa [pairs,List.length_zip,hxlen,hylen,f] using e
        have pxy := unpack_columns cs (old.w x) (old.w y) f hsame cps
        have hzlen : (cs.map Column.z).length = old.dim + f := by simpa using clen
        have hsize : size (cs.map Column.z) = o.d 0 k := by
          rw [size,tally_map]
          change zSize cs = o.d 0 k
          change o.d 0 x + o.d x k = o.d 0 k at geod
          rw [cz,px,geod]
        have hxz : hamming (pad f (old.w x)) (cs.map Column.z) = o.d x k := by
          rw [← pxy.1,hamming_xz,cxz]
        have hyz : hamming (pad f (old.w y)) (cs.map Column.z) = o.d y k := by
          rw [← pxy.2,hamming_yz,cyz]
        let w' a := if a = k then cs.map Column.z else pad f (old.w a)
        have w_new : w' k = cs.map Column.z := by simp [w']
        have w_old (a) (ha : a < k) : w' a = pad f (old.w a) := by simp [w',Nat.ne_of_lt ha]
        have w_new_dist (a) (ha : a < k) (h : o.need a k ∨ o.need k a) :
            hamming (w' a) (w' k) = o.d a k := by
          rcases o.covers a k ha hkn h with e|e
          · change a=x at e
            rw [w_old a ha,w_new,e]
            exact hxz
          · change a=y at e
            rw [w_old a ha,w_new,e]
            exact hyz
        refine ⟨⟨old.dim+f,w',?_,?_,?_⟩⟩
        · intro a ha
          by_cases h : a=k
          · simpa [h,w_new] using hzlen
          · rw [w_old a (by omega)]
            simp [pad,old.length a (by omega)]
        · intro a ha
          by_cases h : a=k
          · simpa [h,w_new] using hsize
          · rw [w_old a (by omega),size_pad]
            exact old.cardinal a (by omega)
        · intro a b ha hb hab
          by_cases hak : a=k
          · subst a
            by_cases hbk : b=k
            · subst b
              rw [hamming_self,o.self]
            · rw [hamming_comm,o.symm k b]
              exact w_new_dist b (by omega) (.inr hab)
          · by_cases hbk : b=k
            · subst b
              exact w_new_dist a (by omega) (.inl hab)
            · have h₁ : a<k := by omega
              have h₂ : b<k := by omega
              rw [w_old a h₁,w_old b h₂,
                hamming_pad _ _ _ ((old.length a h₁).trans (old.length b h₂).symm)]
              exact old.distance a b h₁ h₂ hab

#print axioms realize_prefix
end WidthTwoV2.BagRoot

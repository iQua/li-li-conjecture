import NineSites.Traverse

/-!
A lower bound for the first 64 bits of a transformed mask.
Every selected bit is checked against the actual byte lookups.
A table that fails this check simply disables pruning.
-/
namespace MaskFilter
open NineSites.Topo
set_option autoImplicit false

def Sub (x y : UInt64) : Prop := x ||| y = y

theorem Sub.le {x y : UInt64} (h : Sub x y) : x ≤ y := by
  unfold Sub at h
  apply UInt64.le_iff_toNat_le.mpr
  have w := congrArg UInt64.toNat h
  rw [UInt64.toNat_or] at w
  exact w ▸ (Nat.left_le_or (n:=x.toNat) (m:=y.toNat))

theorem Sub.join {a b x y : UInt64} (hx : Sub a x) (hy : Sub b y) :
    Sub (a ||| b) (x ||| y) := by
  unfold Sub at *
  exact (show (a ||| b) ||| (x ||| y) = (a ||| x) ||| (b ||| y) by ac_rfl).trans
    (by rw [hx, hy])

theorem Sub.extend {a x : UInt64} (hx : Sub a x) (y : UInt64) :
    Sub a (x ||| y) := by
  unfold Sub at *
  rw [← UInt64.or_assoc, hx]

theorem spread (x y z : UInt64) : x &&& (y ||| z) = (x &&& y) ||| (x &&& z) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.and_or_distrib_left]

theorem byte_eq (x s : UInt64) :
    (((x >>> s) &&& 255) <<< s) = (x &&& (255 <<< s)) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft', BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < (s.toBitVec % 64).toNat
  · simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)]
    simp only [h, decide_false, Bool.not_false, Bool.true_and]

theorem split_word (x : UInt64) : x =
    (((x &&& ((255 : UInt64) <<< (0 : UInt64))) ||| (x &&& ((255 : UInt64) <<< (8 : UInt64)))) |||
     ((x &&& ((255 : UInt64) <<< (16 : UInt64))) ||| (x &&& ((255 : UInt64) <<< (24 : UInt64))))) |||
    (((x &&& ((255 : UInt64) <<< (32 : UInt64))) ||| (x &&& ((255 : UInt64) <<< (40 : UInt64)))) |||
     ((x &&& ((255 : UInt64) <<< (48 : UInt64))) ||| (x &&& ((255 : UInt64) <<< (56 : UInt64))))) := by
  simp only [← spread]
  change x = x &&& (~~~(0 : UInt64))
  simp

@[inline] def pick (u bit w : UInt64) := if u &&& w == 0 then 0 else bit

theorem pick_or (u bit x y : UInt64) :
    pick u bit (x ||| y) = pick u bit x ||| pick u bit y := by
  simp only [pick, spread, beq_iff_eq, UInt64.or_eq_zero_iff]
  by_cases hx : u &&& x = 0 <;> by_cases hy : u &&& y = 0 <;> simp [hx, hy]

structure Picks where
  bit63 : UInt64
  bit62 : UInt64
  bit61 : UInt64
  bit60 : UInt64
  bit59 : UInt64
  bit58 : UInt64
  bit57 : UInt64
  bit56 : UInt64
  bit55 : UInt64
  bit54 : UInt64

@[inline] def Picks.key (p : Picks) (w : UInt64) : UInt64 :=
  pick p.bit63 (1 <<< (63 : UInt64)) w |||
  pick p.bit62 (1 <<< (62 : UInt64)) w |||
  pick p.bit61 (1 <<< (61 : UInt64)) w |||
  pick p.bit60 (1 <<< (60 : UInt64)) w |||
  pick p.bit59 (1 <<< (59 : UInt64)) w |||
  pick p.bit58 (1 <<< (58 : UInt64)) w |||
  pick p.bit57 (1 <<< (57 : UInt64)) w |||
  pick p.bit56 (1 <<< (56 : UInt64)) w |||
  pick p.bit55 (1 <<< (55 : UInt64)) w |||
  pick p.bit54 (1 <<< (54 : UInt64)) w

def Picks.zero : Picks := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem Picks.zero_key (p : Picks) : p.key 0 = 0 := by
  simp [key, pick]

theorem Picks.key_zero (w : UInt64) : Picks.zero.key w = 0 := by
  simp [key, zero, pick]

set_option maxHeartbeats 800000 in
theorem Picks.key_or (p : Picks) (x y : UInt64) :
    p.key (x ||| y) = p.key x ||| p.key y := by
  simp only [key, pick_or]
  ac_rfl

def column (g : Sym) (base j : Nat) : UInt64 :=
  (List.range 64).foldl (fun u b =>
    if g.row (8*base+b) == j then u ||| ((1 : UInt64) <<< b.toUInt64) else u) 0

def Picks.propose (g : Sym) (base : Nat) : Picks :=
  ⟨column g base 63,
   column g base 62,
   column g base 61,
   column g base 60,
   column g base 59,
   column g base 58,
   column g base 57,
   column g base 56,
   column g base 55,
   column g base 54⟩

def Picks.valid (p : Picks) (g : Sym) (base : Nat) : Bool :=
  (List.range 8).all fun j => (List.range 256).all fun t =>
    let a := (g.bytes.getD (256*(base+j) + t) ⟨0,0,0⟩).a
    (p.key (t.toUInt64 <<< (8*j).toUInt64) ||| a) == a

theorem Picks.byte_bound {p : Picks} {g : Sym} {base : Nat} (h : p.valid g base)
    (j : Nat) (hj : j < 8) (w : UInt64) :
    Sub (p.key (w &&& ((255 : UInt64) <<< (8*j).toUInt64)))
      (g.at (base+j) w (8*j).toUInt64).a := by
  let x := (w >>> (8*j).toUInt64) &&& 255
  have hlt : x.toNat < 256 := by
    have h1 : x ≤ 255 := UInt64.and_le_right
    exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp h1) (by decide)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
    x.toNat (List.mem_range.mpr hlt)
  have h3 : x.toNat.toUInt64 = x := UInt64.ofNat_toNat
  rw [h3] at h2
  rw [← byte_eq]
  exact beq_iff_eq.mp h2

theorem Picks.word_bound {p : Picks} {g : Sym} {base : Nat} (h : p.valid g base)
    (w : UInt64) : Sub (p.key w) (g.word base w).a := by
  by_cases hw : w == 0
  · replace hw := beq_iff_eq.mp hw
    subst w
    rw [zero_key]
    exact UInt64.zero_or
  · simp only [Sym.word, hw]
    conv => lhs; arg 2; rw [split_word w]
    simp only [key_or]
    exact (((byte_bound h 0 (by decide) w).join (byte_bound h 1 (by decide) w)).join
      ((byte_bound h 2 (by decide) w).join (byte_bound h 3 (by decide) w))).join
      (((byte_bound h 4 (by decide) w).join (byte_bound h 5 (by decide) w)).join
       ((byte_bound h 6 (by decide) w).join (byte_bound h 7 (by decide) w)))

def checked (g : Sym) (base : Nat) : Picks :=
  let p := Picks.propose g base
  if p.valid g base then p else Picks.zero

theorem checked_bound (g : Sym) (base : Nat) (w : UInt64) :
    Sub ((checked g base).key w) (g.word base w).a := by
  simp only [checked]
  split
  · exact Picks.word_bound (by assumption) _
  · rw [Picks.key_zero]
    exact UInt64.zero_or


structure Hint where
  g : Sym
  left : Picks
  right : Picks

def attach (g : Sym) : Hint := ⟨g, checked g 0, checked g 8⟩

@[inline] def Hint.key (h : Hint) (m : Mask) : UInt64 :=
  h.left.key m.a ||| h.right.key m.b

theorem attach_le (g : Sym) (m : Mask) : (attach g).key m ≤ (g.act m).a :=
  (((checked_bound g 0 m.a).join (checked_bound g 8 m.b)).extend
    (g.word 16 m.c).a).le

def choose (m : Mask) (a : Mask × Nat) (h : Hint) : Mask × Nat :=
  let (b,k) := a
  if b.a < h.key m then a else
  let n := h.g.act m
  if n.lt b then (n, 1) else if n == b then (b, k+1) else (b, k)

theorem discard {b n : Mask} (k : Nat) (hlt : b.a < n.a) :
    (if n.lt b then (n, 1) else if n == b then (b, k+1) else (b, k)) = (b,k) := by
  have hne := UInt64.ne_of_lt hlt |>.symm
  have he : (n == b) = false := by
    change (n.a == b.a && (n.b == b.b && n.c == b.c)) = false
    simp [hne]
  simp [Mask.lt, UInt64.lt_asymm hlt, hne, he]

theorem choose_eq (g : Sym) (m : Mask) (a : Mask × Nat) :
    choose m a (attach g) =
      (let (b,k) := a
       let n := g.act m
       if n.lt b then (n, 1) else if n == b then (b,k+1) else (b,k)) := by
  rcases a with ⟨b,k⟩
  simp only [choose]
  split
  · rename_i h
    exact (discard k (UInt64.lt_of_lt_of_le h (attach_le g m))).symm
  · rfl

@[noinline] def fast (hints : List Hint) (m : Mask) : Mask × Nat :=
  hints.foldl (choose m) (m,0)

theorem fast_eq (G : List Sym) : fast (G.map attach) = canon G := by
  funext m
  simp only [fast, canon, List.foldl_map, choose_eq]

#print axioms fast_eq

end MaskFilter

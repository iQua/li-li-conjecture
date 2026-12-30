import Apex21Graph

namespace Apex21

namespace Drawing

abbrev Point := Int × Int
abbrev Line := Int × Int × Int

/-- Integer coordinates of the twenty retained vertices. The value at Z is unused. -/
def point (v : V) : Point :=
  (#[(-8, -10), (-28, -33), (-41, 11), (14, 25),
    (-15, 57), (18, -66), (-53, 74), (-73, 35),
    (-71, -18), (-33, -74), (0, 0), (45, 65),
    (2, 100), (-100, 100), (-75, -60), (-99, -100),
    (41, -24), (100, -100), (99, 95), (73, 24),
    (77, -23)])[v.val]'v.isLt

abbrev kept (e : E) : Prop := (edge e).1 ≠ apex ∧ (edge e).2 ≠ apex
abbrev endpoint (e : E) (v : V) : Prop := v = (edge e).1 ∨ v = (edge e).2

theorem sizes :
    ((List.finRange 21).filter fun v => v != apex).length = 20 ∧
    ((List.finRange 38).filter fun e => decide (kept e)).length = 32 := by decide

theorem distinct : ∀ v w : V, point v = point w → v = w := by decide

/-- The affine form of the oriented line through a and b. -/
def through (a b : Point) : Line :=
  (a.2 - b.2, b.1 - a.1, a.1 * b.2 - a.2 * b.1)

def line (e : E) (rev : Bool) : Line :=
  let a := point (edge e).1
  let b := point (edge e).2
  if rev then through b a else through a b

def vertical (v : V) (rev : Bool) : Line :=
  if rev then (-1, 0, (point v).1) else (1, 0, -(point v).1)

def value (l : Line) (p : Point) : Int := l.1 * p.1 + l.2.1 * p.2 + l.2.2

abbrev positivePair (x y : Int) : Prop := (0 < x ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 < y)

abbrev oneSide (l : Line) (e : E) : Prop :=
  positivePair (value l (point (edge e).1)) (value l (point (edge e).2))

theorem throughEdge : ∀ (e : E) (s : Bool),
    value (line e s) (point (edge e).1) = 0 ∧
    value (line e s) (point (edge e).2) = 0 := by decide

theorem throughVertex : ∀ (v : V) (s : Bool), value (vertical v s) (point v) = 0 := by
  decide

theorem vertexTest : ∀ (e : E) (v : V), kept e → v ≠ apex →
    value (line e false) (point v) ≠ 0 ∨ ∃ s, oneSide (vertical v s) e := by decide

/-- For every two distinct edges, one supporting line separates their interiors.
    This includes pairs meeting at a common endpoint. -/
theorem edgeTest : ∀ e f : E, kept e → kept f → e ≠ f →
    (∃ s, oneSide (line e s) f) ∨ (∃ s, oneSide (line f s) e) := by decide

/-- The scalar laws needed for straight segments over an ordered field. -/
structure Scalars (R : Type) where
  cast : Int → R
  add : R → R → R
  mul : R → R → R
  positive : R → Prop
  inject : ∀ a b, cast a = cast b → a = b
  castAdd : ∀ a b, cast (a + b) = add (cast a) (cast b)
  castMul : ∀ a b, cast (a * b) = mul (cast a) (cast b)
  zeroAdd : ∀ a, add (cast 0) a = a
  addZero : ∀ a, add a (cast 0) = a
  mulZero : ∀ a, mul a (cast 0) = cast 0
  oneMul : ∀ a, mul (cast 1) a = a
  exchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  mulSwap : ∀ a b c, mul a (mul b c) = mul b (mul a c)
  mulAdd : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  addMul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  castPos : ∀ a, 0 < a → positive (cast a)
  mulPos : ∀ {a b}, positive a → positive b → positive (mul a b)
  addPos : ∀ {a b}, positive a → positive b → positive (add a b)
  neZero : ∀ {a}, positive a → a ≠ cast 0

namespace Scalars

variable {R : Type} (S : Scalars R)

def loc (v : V) : R × R := (S.cast (point v).1, S.cast (point v).2)

def eval (l : Line) (q : R × R) : R :=
  S.add (S.add (S.mul (S.cast l.1) q.1) (S.mul (S.cast l.2.1) q.2)) (S.cast l.2.2)

def mix (a b : R) (p q : Point) : R × R :=
  (S.add (S.mul a (S.cast p.1)) (S.mul b (S.cast q.1)),
   S.add (S.mul a (S.cast p.2)) (S.mul b (S.cast q.2)))

def Interior (e : E) (x : R × R) : Prop :=
  ∃ a b, S.positive a ∧ S.positive b ∧ S.add a b = S.cast 1 ∧
    x = S.mix a b (point (edge e).1) (point (edge e).2)

def Segment (e : E) (x : R × R) : Prop :=
  S.Interior e x ∨ ∃ v, endpoint e v ∧ x = S.loc v

theorem locInjective (v w : V) (h : S.loc v = S.loc w) : v = w := by
  apply distinct v w
  exact Prod.ext (S.inject _ _ (congrArg Prod.fst h)) (S.inject _ _ (congrArg Prod.snd h))

theorem evalLoc (l : Line) (v : V) : S.eval l (S.loc v) = S.cast (value l (point v)) := by
  simp only [eval, loc, value, S.castAdd, S.castMul]

theorem evalMix (l : Line) (a b : R) (p q : Point) (h : S.add a b = S.cast 1) :
    S.eval l (S.mix a b p q) =
      S.add (S.mul a (S.cast (value l p))) (S.mul b (S.cast (value l q))) := by
  have part (i u v : Int) :
      S.mul (S.cast i) (S.add (S.mul a (S.cast u)) (S.mul b (S.cast v))) =
      S.add (S.mul a (S.cast (i * u))) (S.mul b (S.cast (i * v))) := by
    rw [S.mulAdd, S.mulSwap (S.cast i) a, S.mulSwap (S.cast i) b, S.castMul, S.castMul]
  have hc : S.cast l.2.2 = S.add (S.mul a (S.cast l.2.2)) (S.mul b (S.cast l.2.2)) := by
    rw [← S.addMul, h, S.oneMul]
  simp only [eval, mix, part]
  rw [S.exchange, hc, S.exchange]
  simp only [value, S.castAdd, S.mulAdd]

theorem positiveMix {a b : R} {u v : Int} (ha : S.positive a) (hb : S.positive b)
    (h : positivePair u v) : S.add (S.mul a (S.cast u)) (S.mul b (S.cast v)) ≠ S.cast 0 := by
  apply S.neZero
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h₁ := S.mulPos ha (S.castPos u hu)
    rcases (by omega : 0 = v ∨ 0 < v) with hv | hv
    · rw [← hv, S.mulZero, S.addZero]
      exact h₁
    · exact S.addPos h₁ (S.mulPos hb (S.castPos v hv))
  · have h₂ := S.mulPos hb (S.castPos v hv)
    rcases (by omega : 0 = u ∨ 0 < u) with hu | hu
    · rw [← hu, S.mulZero, S.zeroAdd]
      exact h₂
    · exact S.addPos (S.mulPos ha (S.castPos u hu)) h₂

theorem onLine {e : E} {x : R × R} (hx : S.Interior e x) (s : Bool) :
    S.eval (line e s) x = S.cast 0 := by
  rcases hx with ⟨a, b, _, _, h, rfl⟩
  rw [S.evalMix _ _ _ _ _ h, (throughEdge e s).1, (throughEdge e s).2,
      S.mulZero, S.mulZero, S.zeroAdd]

theorem offLine {e : E} {x : R × R} {l : Line} (hx : S.Interior e x) (hs : oneSide l e) :
    S.eval l x ≠ S.cast 0 := by
  rcases hx with ⟨a, b, ha, hb, h, rfl⟩
  rw [S.evalMix _ _ _ _ _ h]
  exact S.positiveMix ha hb hs

theorem vertexAvoidance (e : E) (v : V) (he : kept e) (hv : v ≠ apex) :
    ¬ S.Interior e (S.loc v) := by
  intro hx
  rcases vertexTest e v he hv with h | ⟨s, h⟩
  · have hl := S.onLine hx false
    rw [S.evalLoc] at hl
    exact h (S.inject _ _ hl)
  · apply S.offLine hx h
    rw [S.evalLoc, throughVertex]

theorem interiorsDisjoint {e f : E} (he : kept e) (hf : kept f) (h : e ≠ f)
    (x : R × R) (hx : S.Interior e x) (hy : S.Interior f x) : False := by
  rcases edgeTest e f he hf h with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact S.offLine hy hs (S.onLine hx s)
  · exact S.offLine hx hs (S.onLine hy s)

/-- Every intersection of distinct closed segments is a common graph endpoint. -/
theorem intersections {e f : E} (he : kept e) (hf : kept f) (h : e ≠ f)
    (x : R × R) (hx : S.Segment e x) (hy : S.Segment f x) :
    ∃ v, endpoint e v ∧ endpoint f v ∧ x = S.loc v := by
  have remains {d : E} {v : V} (hd : kept d) (hv : endpoint d v) : v ≠ apex := by
    rcases hv with rfl | rfl
    · exact hd.1
    · exact hd.2
  rcases hx with hx | ⟨v, hv, rfl⟩
  · rcases hy with hy | ⟨w, hw, rfl⟩
    · exact (S.interiorsDisjoint he hf h x hx hy).elim
    · exact (S.vertexAvoidance e w he (remains hf hw) hx).elim
  · rcases hy with hy | ⟨w, hw, hw'⟩
    · exact (S.vertexAvoidance f v hf (remains he hv) hy).elim
    · have hvw := S.locInjective v w hw'
      subst w
      exact ⟨v, hv, hw, rfl⟩

end Scalars

/-- Distinct vertices, no vertex in a segment interior, and no intersections
    except at a common endpoint after deletion of the apex. -/
def Straight {R : Type} (S : Scalars R) : Prop :=
  (∀ v w, S.loc v = S.loc w → v = w) ∧
  (∀ e v, kept e → v ≠ apex → ¬ S.Interior e (S.loc v)) ∧
  (∀ e f, kept e → kept f → e ≠ f → ∀ x, S.Segment e x → S.Segment f x →
    ∃ v, endpoint e v ∧ endpoint f v ∧ x = S.loc v)

theorem straight {R : Type} (S : Scalars R) : Straight S :=
  ⟨S.locInjective, S.vertexAvoidance, fun _ _ => S.intersections⟩

end Drawing

namespace Subdivision

abbrev Three := Fin 3

/-- The six branch vertices together with all internal vertices are distinct.
    The consecutive pairs of each path are physical edges in either direction. -/
def K33 (left right : Three → V) (inside : Three → Three → List V) : Prop :=
  let ids := List.finRange 3
  (ids.map left ++ ids.map right ++ ids.flatMap (fun i => ids.flatMap (inside i))).Nodup ∧
  ∀ i j, ∀ pair ∈ (left i :: inside i j).zip (inside i j ++ [right j]),
    ∃ e ∈ List.finRange 38, edge e = pair ∨ edge e = pair.swap

/-- Branch sets {U, E, Z} and {B, D, X}. Only U to X uses internal vertices. -/
def left (i : Three) : V := (#[4, 12, apex])[i.val]'i.isLt
def right (j : Three) : V := (#[6, 11, 18])[j.val]'j.isLt
def inside (i j : Three) : List V :=
  if i = 0 ∧ j = 2 then [7, 13, 15, 17] else []

theorem original : K33 left right inside := by
  dsimp only [K33]
  decide

end Subdivision

end Apex21

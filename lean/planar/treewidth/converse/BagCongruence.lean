import BagRoot

namespace WidthTwoV2.BagRoot

def normalize (c : Column) : Pair := (c.x != c.y, c.x != c.z)

def denormalize (a : Pair) : Column := ⟨false,a.1,a.2⟩

def invert (c : Column) : Column := ⟨!c.x,!c.y,!c.z⟩

def xyDistance : List Column → Nat := tally (fun c => c.x != c.y)

theorem stats_normalize (cs : List Column) :
    xSize (cs.map normalize) = xyDistance cs ∧
    ySize (cs.map normalize) = xzDistance cs ∧
    pairDistance (cs.map normalize) = yzDistance cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
      obtain ⟨x,y,z⟩ := c
      cases x <;> cases y <;> cases z <;>
        simp [List.map,normalize,xSize,ySize,pairDistance,xyDistance,xzDistance,yzDistance,tally] at ih ⊢ <;>
        rcases ih with ⟨h₁,h₂,h₃⟩ <;> simp [h₁,h₂,h₃]

theorem pair_count_equations (cs : List Pair) :
    cs.count (true,false) + cs.count (true,true) = xSize cs ∧
    cs.count (false,true) + cs.count (true,true) = ySize cs ∧
    cs.count (false,true) + cs.count (true,false) = pairDistance cs ∧
    cs.count (false,false) + cs.count (false,true) + cs.count (true,false) +
      cs.count (true,true) = cs.length := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
      obtain ⟨x,y⟩ := c
      rcases ih with ⟨h₁,h₂,h₃,h₄⟩
      cases x <;> cases y <;>
        simp [xSize, ySize, pairDistance, tally] at * <;> omega

-- Congruence is generated exactly by reordering coordinates and swapping
-- the two basis vectors of any one coordinate (flipping all three bits).
inductive Gauge : List Column → List Column → Prop
  | nil : Gauge [] []
  | cons : Gauge a b → Gauge (x::a) (x::b)
  | flip : Gauge (x::a) ((invert x)::a)
  | swap : Gauge (y::x::a) (x::y::a)
  | trans : Gauge a b → Gauge b c → Gauge a c

theorem gauge_refl (cs : List Column) : Gauge cs cs := by
  induction cs with
  | nil => exact .nil
  | cons x xs ih => exact .cons ih

theorem invert_invert (c : Column) : invert (invert c) = c := by
  cases c
  simp [invert]

theorem gauge_symm (h : Gauge a b) : Gauge b a := by
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons ih
  | flip => simpa only [invert_invert] using (Gauge.flip (x := invert _))
  | swap => exact .swap
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem gauge_of_perm (h : List.Perm a b) : Gauge a b := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih
  | swap => exact .swap
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem gauge_normalize (cs : List Column) :
    Gauge cs ((cs.map normalize).map denormalize) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
      obtain ⟨x,y,z⟩ := c
      have h₀ := Gauge.cons (x := ⟨x,y,z⟩) ih
      cases x
      · simpa [normalize,denormalize] using h₀
      · have h₁ := Gauge.trans h₀ (Gauge.flip (x := ⟨true,y,z⟩)
              (a := (List.map denormalize (List.map normalize cs))))
        cases y <;> cases z <;> simpa [normalize,denormalize,invert] using h₁

-- V2 Appendix A: distances determine the coordinate gauge for three sets.
theorem three_column_gauge (as bs : List Column) (hlen : as.length = bs.length)
    (hxy : xyDistance as = xyDistance bs) (hxz : xzDistance as = xzDistance bs)
    (hyz : yzDistance as = yzDistance bs) :
    Gauge as bs := by
  let ap := as.map normalize
  let bp := bs.map normalize
  have hl : ap.length = bp.length := by simpa [ap,bp] using hlen
  have hs₁ := stats_normalize as
  have hs₂ := stats_normalize bs
  change xSize ap = _ ∧ ySize ap = _ ∧ pairDistance ap = _ at hs₁
  change xSize bp = _ ∧ ySize bp = _ ∧ pairDistance bp = _ at hs₂
  have ha := pair_count_equations ap
  have hb := pair_count_equations bp
  have hp : ap.Perm bp := by
    apply List.perm_iff_count.2
    rintro ⟨x,y⟩
    rcases hs₁ with ⟨h₁,h₂,h₃⟩
    rcases hs₂ with ⟨h₄,h₅,h₆⟩
    rcases ha with ⟨h₇,h₈,h₉,h₁₀⟩
    rcases hb with ⟨h₁₁,h₁₂,h₁₃,h₁₄⟩
    cases x <;> cases y <;> omega
  exact .trans (gauge_normalize as)
    (.trans (gauge_of_perm (hp.map denormalize)) (gauge_symm (gauge_normalize bs)))

#print axioms three_column_gauge

end WidthTwoV2.BagRoot

import AxisIso
import RootPrefix

namespace WidthTwoV2.BagRoot

def pack : List Bool → List Bool → List Bool → List Column
  | x::xs,y::ys,z::zs => ⟨x,y,z⟩ :: pack xs ys zs
  | _,_,_ => []

theorem pack_projections (xs ys zs : List Bool) (h₁ : xs.length=ys.length)
    (h₂ : xs.length=zs.length) :
    (pack xs ys zs).map Column.x=xs ∧ (pack xs ys zs).map Column.y=ys ∧
    (pack xs ys zs).map Column.z=zs := by
  induction xs generalizing ys zs with
  | nil =>
      have ey : ys = [] := List.length_eq_zero_iff.mp h₁.symm
      have ez : zs = [] := List.length_eq_zero_iff.mp h₂.symm
      subst ey ez
      simp [pack]
  | cons x xs ih =>
      cases ys with
      | nil => simp at h₁
      | cons y ys =>
          cases zs with
          | nil => simp at h₂
          | cons z zs =>
              have ⟨a,b,c⟩ := ih ys zs (by simpa using h₁) (by simpa using h₂)
              simp [pack,a,b,c]

theorem hamming_xy (cs : List Column) :
    hamming (cs.map Column.x) (cs.map Column.y) = xyDistance cs := by
  rw [hamming,zip_maps_same,pairDistance,tally_map]
  simp [xyDistance,Function.comp_def]

theorem congruent_packed_words
    (x y z xe ye ze : List Bool) (hxy : x.length=y.length) (hxz : x.length=z.length)
    (hxye : xe.length=ye.length) (hxze : xe.length=ze.length) (hL : x.length=xe.length)
    (d₁ : hamming x y = hamming xe ye) (d₂ : hamming x z = hamming xe ze)
    (d₃ : hamming y z = hamming ye ze) :
    Nonempty (AxisIso (pack x y z) (pack xe ye ze)) := by
  obtain ⟨px,py,pz⟩ := pack_projections x y z hxy hxz
  obtain ⟨pe,qe,re⟩ := pack_projections xe ye ze hxye hxze
  apply three_column_axis_iso
  · have a := congrArg List.length px
    have b := congrArg List.length pe
    simp only [List.length_map] at a b
    omega
  · rwa [← hamming_xy,← hamming_xy,px,py,pe,qe]
  · rwa [← hamming_xz,← hamming_xz,px,pz,pe,re]
  · rwa [← hamming_yz,← hamming_yz,py,pz,qe,re]

def Bank.pad_to {n k : Nat} {o : RootOrder n} (B : Bank o k)
    (dim : Nat) (h : B.dim≤dim) : Bank o k where
  dim := dim
  w := fun i => pad (dim-B.dim) (B.w i)
  length := by
    intro a ha
    simp only [pad,List.length_append,List.length_replicate,B.length a ha]
    omega
  cardinal := by
    intro a ha
    rw [size_pad]
    exact B.cardinal a ha
  distance := by
    intro a b ha hb hn
    rw [hamming_pad _ _ _ ((B.length a ha).trans (B.length b hb).symm)]
    exact B.distance a b ha hb hn

#print axioms congruent_packed_words
#print axioms Bank.pad_to
end WidthTwoV2.BagRoot

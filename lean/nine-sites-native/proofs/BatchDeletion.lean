import Ranges

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The eight sets of facet blocks and the initial orbit

The blocks for an orbit all use the same ordered array as the step test.
The argument does not use any hash of that array.
-/
namespace NineSites.Batches
open NineSites.Topo

abbrev Data := Array (Array Int)
abbrev Step := Nat × Nat × List Block

def ids (rs : List Step) := rs.map Prod.fst ++ [0]

def partitions (rs : List Step) : Bool :=
  ids rs == removedIds && rs.all fun u => covers 0 u.2.1 u.2.2

structure RemovalWork where
  copies : Nat → Data
  facets : Nat → Array Mask
  witness : Nat → Mask → Array Int

def deletion (d : Data) (w : RemovalWork) : List Step → Bool
  | [] => isOrbit (d.getD 0 #[]) (w.copies 0)
  | (u, n, bs) :: rs =>
      let x := d.getD u #[]
      let F := w.facets u
      isOrbit x (w.copies u) &&
        stepOk x ((ids rs).map w.copies) (w.copies u) F (w.witness u) &&
        F.size == n && bs.all (testPart x F) && deletion d w rs

theorem deletion_sound {d : Data} {w : RemovalWork} {rs : List Step}
    (hc : (rs.all fun u => covers 0 u.2.1 u.2.2) = true)
    (hd : deletion d w rs = true) : Removed d (ids rs) ((ids rs).map w.copies) := by
  induction rs with
  | nil => exact Removed.cuts hd
  | cons q rs ih =>
    obtain ⟨u,n,bs⟩ := q
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [deletion, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨⟨⟨ho, hs⟩, he⟩, hb⟩, hr⟩ := hd
    have h : covers 0 (w.facets u).size bs = true := by rw [he]; exact hc.1
    exact (ih hc.2 hr).step ho hs (allParts h hb)

theorem removed {d : Data} {w : RemovalWork} {rs : List Step}
    (hc : partitions rs = true) (hd : deletion d w rs = true) :
    ∃ Ls, Removed d [191,190,11,10,9,2,3,1,0] Ls := by
  simp only [partitions, Bool.and_eq_true, beq_iff_eq] at hc
  change ∃ Ls, Removed d removedIds Ls
  rw [← hc.1]
  exact ⟨_, deletion_sound hc.2 hd⟩

#print axioms removed
end NineSites.Batches

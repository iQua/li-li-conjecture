import PlanarWidthLift
import WidthExamples
import UnitDataLinks

namespace ThreeFansUnit.Bipartite374
open PlanarV2
def liftedBaseBags : Array (List (Fin 27)) := #[[0, 1, 2, 4], [0, 1, 4, 6], [0, 1, 6, 10], [0, 1, 10, 12], [0, 1, 12, 14], [0, 1, 14, 18], [0, 1, 18, 20], [0, 1, 20, 22], [3, 2, 4], [5, 4, 6], [7, 1, 2, 4], [8, 1, 4, 6], [9, 1, 2], [11, 10, 12], [13, 12, 14], [15, 1, 10, 12], [16, 1, 12, 14], [17, 6, 1, 10], [19, 18, 20], [21, 20, 22], [23, 1, 18, 20], [24, 1, 20, 22], [25, 14, 1, 18], [26, 1, 22]]
def liftedBaseParents : Array Nat := #[0, 0, 1, 2, 3, 4, 5, 6, 0, 1, 0, 1, 0, 3, 4, 3, 4, 2, 6, 7, 6, 7, 5, 7]
def liftedBaseTops : Array Nat := #[0, 0, 0, 8, 0, 9, 1, 10, 11, 12, 2, 13, 3, 14, 4, 15, 16, 17, 5, 18, 6, 19, 7, 20, 21, 22, 23]
def liftedBaseBag (i : Nat) : List (Fin 27) := liftedBaseBags[i]?.getD []
def liftedBasePar (i : Nat) : Nat := liftedBaseParents[i]?.getD 0
def liftedBaseTop (i : Fin 27) : Nat := liftedBaseTops[i.val]?.getD 0
private def neighborsRow0 : Array (List (Fin 27)) := #[[1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0]]
private def neighborsRow1 : Array (List (Fin 27)) := #[[1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0], [1, 0]]
private def neighborsRow2 : Array (List (Fin 27)) := #[[0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [7, 1], [7, 1], [7, 1], [7, 1], [1, 7], [8, 1], [8, 1], [8, 1], [8, 1], [1, 8]]
private def neighborsRow3 : Array (List (Fin 27)) := #[[9, 1], [9, 1], [7, 2], [7, 4], [8, 4], [8, 6], [9, 2], [2, 9], [17, 6], [6, 17], [3, 2], [3, 4], [4, 3], [4, 3], [4, 3], [4, 3]]
private def neighborsRow4 : Array (List (Fin 27)) := #[[4, 3], [4, 3], [5, 4], [4, 5], [4, 5], [4, 5], [4, 5], [4, 5], [4, 5], [5, 6], [2, 0], [2, 0], [0, 2], [0, 2], [4, 0], [4, 0]]
private def neighborsRow5 : Array (List (Fin 27)) := #[[4, 0], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [0, 4], [6, 0]]
private def neighborsRow6 : Array (List (Fin 27)) := #[[6, 0], [0, 6], [0, 6], [15, 1], [15, 1], [15, 1], [15, 1], [1, 15], [16, 1], [16, 1], [16, 1], [16, 1], [1, 16], [17, 1], [17, 1], [17, 1]]
private def neighborsRow7 : Array (List (Fin 27)) := #[[17, 1], [15, 10], [15, 12], [16, 12], [16, 14], [17, 10], [10, 17], [25, 14], [14, 25], [11, 10], [11, 12], [12, 11], [12, 11], [12, 11], [12, 11], [12, 11]]
private def neighborsRow8 : Array (List (Fin 27)) := #[[12, 11], [13, 12], [12, 13], [12, 13], [12, 13], [12, 13], [12, 13], [12, 13], [13, 14], [10, 0], [10, 0], [0, 10], [0, 10], [12, 0], [12, 0], [12, 0]]
private def neighborsRow9 : Array (List (Fin 27)) := #[[0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [0, 12], [14, 0], [14, 0]]
private def neighborsRow10 : Array (List (Fin 27)) := #[[0, 14], [0, 14], [23, 1], [23, 1], [23, 1], [23, 1], [1, 23], [24, 1], [24, 1], [24, 1], [24, 1], [1, 24], [25, 1], [25, 1], [25, 1], [25, 1]]
private def neighborsRow11 : Array (List (Fin 27)) := #[[26, 1], [26, 1], [23, 18], [23, 20], [24, 20], [24, 22], [25, 18], [18, 25], [26, 22], [22, 26], [19, 18], [19, 20], [20, 19], [20, 19], [20, 19], [20, 19]]
private def neighborsRow12 : Array (List (Fin 27)) := #[[20, 19], [20, 19], [21, 20], [20, 21], [20, 21], [20, 21], [20, 21], [20, 21], [20, 21], [21, 22], [18, 0], [18, 0], [0, 18], [0, 18], [20, 0], [20, 0]]
private def neighborsRow13 : Array (List (Fin 27)) := #[[20, 0], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [0, 20], [22, 0]]
private def neighborsRow14 : Array (List (Fin 27)) := #[[22, 0], [0, 22], [0, 22], [7], [8], [9], [7], [8], [17], [7], [8], [9], [7], [8], [17], [7]]
private def neighborsRow15 : Array (List (Fin 27)) := #[[8], [9], [17], [3], [5], [3], [5], [15], [16], [17], [15], [16], [25], [15], [16], [17]]
private def neighborsRow16 : Array (List (Fin 27)) := #[[15], [16], [25], [15], [16], [17], [25], [11], [13], [11], [13], [23], [24], [25], [23], [24]]
private def neighborsRow17 : Array (List (Fin 27)) := #[[26], [23], [24], [25], [23], [24], [26], [23], [24], [25], [26], [19], [21], [19], [21], [11]]
private def neighborsRow18 : Array (List (Fin 27)) := #[[11], [11], [13], [13], [13], [19], [19], [19], [21], [21], [21], [6], [2], [4], [4], [17]]
private def neighborsRow19 : Array (List (Fin 27)) := #[[9], [15], [16], [3], [3], [3], [5], [5], [5], [19], [19], [19], [21], [21], [21], [14]]
private def neighborsRow20 : Array (List (Fin 27)) := #[[10], [12], [12], [25], [17], [23], [24], [3], [3], [3], [5], [5], [5], [11], [11], [11]]
private def neighborsRow21 : Array (List (Fin 27)) := #[[13], [13], [13], [22], [18], [20], [20], [26], [25], [7], [8]]
def liftedneighbors (x : Nat) : List (Fin 27) :=
  (if x < 176 then (if x < 80 then (if x < 32 then (if x < 16 then neighborsRow0[x]?.getD [] else neighborsRow1[x - 16]?.getD []) else (if x < 48 then neighborsRow2[x - 32]?.getD [] else (if x < 64 then neighborsRow3[x - 48]?.getD [] else neighborsRow4[x - 64]?.getD []))) else (if x < 128 then (if x < 96 then neighborsRow5[x - 80]?.getD [] else (if x < 112 then neighborsRow6[x - 96]?.getD [] else neighborsRow7[x - 112]?.getD [])) else (if x < 144 then neighborsRow8[x - 128]?.getD [] else (if x < 160 then neighborsRow9[x - 144]?.getD [] else neighborsRow10[x - 160]?.getD [])))) else (if x < 256 then (if x < 208 then (if x < 192 then neighborsRow11[x - 176]?.getD [] else neighborsRow12[x - 192]?.getD []) else (if x < 224 then neighborsRow13[x - 208]?.getD [] else (if x < 240 then neighborsRow14[x - 224]?.getD [] else neighborsRow15[x - 240]?.getD []))) else (if x < 304 then (if x < 272 then neighborsRow16[x - 256]?.getD [] else (if x < 288 then neighborsRow17[x - 272]?.getD [] else neighborsRow18[x - 288]?.getD [])) else (if x < 320 then neighborsRow19[x - 304]?.getD [] else (if x < 336 then neighborsRow20[x - 320]?.getD [] else neighborsRow21[x - 336]?.getD [])))))
private def anchorsRow0 : Array (Nat) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def anchorsRow1 : Array (Nat) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def anchorsRow2 : Array (Nat) := #[0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11]
private def anchorsRow3 : Array (Nat) := #[12, 12, 10, 10, 11, 11, 12, 12, 17, 17, 8, 8, 8, 8, 8, 8]
private def anchorsRow4 : Array (Nat) := #[8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0]
private def anchorsRow5 : Array (Nat) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def anchorsRow6 : Array (Nat) := #[1, 1, 1, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17]
private def anchorsRow7 : Array (Nat) := #[17, 15, 15, 16, 16, 17, 17, 22, 22, 13, 13, 13, 13, 13, 13, 13]
private def anchorsRow8 : Array (Nat) := #[13, 14, 14, 14, 14, 14, 14, 14, 14, 2, 2, 2, 2, 3, 3, 3]
private def anchorsRow9 : Array (Nat) := #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4]
private def anchorsRow10 : Array (Nat) := #[4, 4, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22]
private def anchorsRow11 : Array (Nat) := #[23, 23, 20, 20, 21, 21, 22, 22, 23, 23, 18, 18, 18, 18, 18, 18]
private def anchorsRow12 : Array (Nat) := #[18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 5, 5, 5, 5, 6, 6]
private def anchorsRow13 : Array (Nat) := #[6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7]
private def anchorsRow14 : Array (Nat) := #[7, 7, 7, 10, 11, 12, 10, 11, 17, 10, 11, 12, 10, 11, 17, 10]
private def anchorsRow15 : Array (Nat) := #[11, 12, 17, 8, 9, 8, 9, 15, 16, 17, 15, 16, 22, 15, 16, 17]
private def anchorsRow16 : Array (Nat) := #[15, 16, 22, 15, 16, 17, 22, 13, 14, 13, 14, 20, 21, 22, 20, 21]
private def anchorsRow17 : Array (Nat) := #[23, 20, 21, 22, 20, 21, 23, 20, 21, 22, 23, 18, 19, 18, 19, 13]
private def anchorsRow18 : Array (Nat) := #[13, 13, 14, 14, 14, 18, 18, 18, 19, 19, 19, 1, 0, 0, 0, 17]
private def anchorsRow19 : Array (Nat) := #[12, 15, 16, 8, 8, 8, 9, 9, 9, 18, 18, 18, 19, 19, 19, 4]
private def anchorsRow20 : Array (Nat) := #[2, 3, 3, 22, 17, 20, 21, 8, 8, 8, 9, 9, 9, 13, 13, 13]
private def anchorsRow21 : Array (Nat) := #[14, 14, 14, 7, 5, 6, 6, 23, 22, 10, 11]
def liftedanchors (x : Nat) : Nat :=
  (if x < 176 then (if x < 80 then (if x < 32 then (if x < 16 then anchorsRow0[x]?.getD 0 else anchorsRow1[x - 16]?.getD 0) else (if x < 48 then anchorsRow2[x - 32]?.getD 0 else (if x < 64 then anchorsRow3[x - 48]?.getD 0 else anchorsRow4[x - 64]?.getD 0))) else (if x < 128 then (if x < 96 then anchorsRow5[x - 80]?.getD 0 else (if x < 112 then anchorsRow6[x - 96]?.getD 0 else anchorsRow7[x - 112]?.getD 0)) else (if x < 144 then anchorsRow8[x - 128]?.getD 0 else (if x < 160 then anchorsRow9[x - 144]?.getD 0 else anchorsRow10[x - 160]?.getD 0)))) else (if x < 256 then (if x < 208 then (if x < 192 then anchorsRow11[x - 176]?.getD 0 else anchorsRow12[x - 192]?.getD 0) else (if x < 224 then anchorsRow13[x - 208]?.getD 0 else (if x < 240 then anchorsRow14[x - 224]?.getD 0 else anchorsRow15[x - 240]?.getD 0))) else (if x < 304 then (if x < 272 then anchorsRow16[x - 256]?.getD 0 else (if x < 288 then anchorsRow17[x - 272]?.getD 0 else anchorsRow18[x - 288]?.getD 0)) else (if x < 320 then anchorsRow19[x - 304]?.getD 0 else (if x < 336 then anchorsRow20[x - 320]?.getD 0 else anchorsRow21[x - 336]?.getD 0)))))

def supply : PlanarV2.Graph 374 :=
  PlanarV2.graphOf 374 (links.map fun e => (e.u,e.v))

def endFits (a b : Nat) : Bool :=
  decide (27 ≤ b ∧ b < 374) &&
  (liftedneighbors (b - 27)).any (fun v => v.val == a)

def edgeFits (e : ThreeFansUnit.Edge) : Bool :=
  endFits e.u e.v || endFits e.v e.u

def slotFits (j : Nat) : Prop :=
  liftedanchors j < 24 ∧
  (liftedneighbors j).length = (if j < 227 then 2 else 1) ∧
  (liftedneighbors j).all (fun v => decide (v ∈ liftedBaseBag (liftedanchors j))) = true ∧
  (if j < 227 then
    match liftedneighbors j with
    | [a,b] => G3 a b
    | _ => false
  else true) = true

instance slotFitsDec (j : Nat) : Decidable (slotFits j) := by unfold slotFits; infer_instance

end ThreeFansUnit.Bipartite374


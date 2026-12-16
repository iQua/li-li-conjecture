import Distance

/-! Metric-only extract of `../../fans/Joined.lean`:
identical edge list, demand table, and potentials. Only the original
weighted-distance certificate is needed here. Other fields are unused.
-/
namespace ThreeFans.Joined
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def links : List Edge := [
  ⟨0,1,38⟩,
  ⟨7,1,5⟩,
  ⟨8,1,5⟩,
  ⟨9,1,2⟩,
  ⟨7,2,1⟩,
  ⟨7,4,1⟩,
  ⟨8,4,1⟩,
  ⟨8,6,1⟩,
  ⟨9,2,2⟩,
  ⟨17,6,2⟩,
  ⟨3,2,1⟩,
  ⟨3,4,7⟩,
  ⟨5,4,7⟩,
  ⟨5,6,1⟩,
  ⟨0,2,4⟩,
  ⟨0,4,17⟩,
  ⟨0,6,4⟩,
  ⟨15,1,5⟩,
  ⟨16,1,5⟩,
  ⟨17,1,4⟩,
  ⟨15,10,1⟩,
  ⟨15,12,1⟩,
  ⟨16,12,1⟩,
  ⟨16,14,1⟩,
  ⟨17,10,2⟩,
  ⟨25,14,2⟩,
  ⟨11,10,1⟩,
  ⟨11,12,7⟩,
  ⟨13,12,7⟩,
  ⟨13,14,1⟩,
  ⟨0,10,4⟩,
  ⟨0,12,17⟩,
  ⟨0,14,4⟩,
  ⟨23,1,5⟩,
  ⟨24,1,5⟩,
  ⟨25,1,4⟩,
  ⟨26,1,2⟩,
  ⟨23,18,1⟩,
  ⟨23,20,1⟩,
  ⟨24,20,1⟩,
  ⟨24,22,1⟩,
  ⟨25,18,2⟩,
  ⟨26,22,2⟩,
  ⟨19,18,1⟩,
  ⟨19,20,7⟩,
  ⟨21,20,7⟩,
  ⟨21,22,1⟩,
  ⟨0,18,4⟩,
  ⟨0,20,17⟩,
  ⟨0,22,4⟩]

def demands : Array Demand := #[
  ⟨7,11,4⟩,
  ⟨8,11,4⟩,
  ⟨9,11,4⟩,
  ⟨7,13,4⟩,
  ⟨8,13,4⟩,
  ⟨17,13,4⟩,
  ⟨7,19,4⟩,
  ⟨8,19,4⟩,
  ⟨9,19,4⟩,
  ⟨7,21,4⟩,
  ⟨8,21,4⟩,
  ⟨17,21,4⟩,
  ⟨7,6,3⟩,
  ⟨8,2,3⟩,
  ⟨9,4,3⟩,
  ⟨17,4,3⟩,
  ⟨3,17,4⟩,
  ⟨5,9,4⟩,
  ⟨3,15,4⟩,
  ⟨5,16,4⟩,
  ⟨15,3,4⟩,
  ⟨16,3,4⟩,
  ⟨17,3,4⟩,
  ⟨15,5,4⟩,
  ⟨16,5,4⟩,
  ⟨25,5,4⟩,
  ⟨15,19,4⟩,
  ⟨16,19,4⟩,
  ⟨17,19,4⟩,
  ⟨15,21,4⟩,
  ⟨16,21,4⟩,
  ⟨25,21,4⟩,
  ⟨15,14,3⟩,
  ⟨16,10,3⟩,
  ⟨17,12,3⟩,
  ⟨25,12,3⟩,
  ⟨11,25,4⟩,
  ⟨13,17,4⟩,
  ⟨11,23,4⟩,
  ⟨13,24,4⟩,
  ⟨23,3,4⟩,
  ⟨24,3,4⟩,
  ⟨25,3,4⟩,
  ⟨23,5,4⟩,
  ⟨24,5,4⟩,
  ⟨26,5,4⟩,
  ⟨23,11,4⟩,
  ⟨24,11,4⟩,
  ⟨25,11,4⟩,
  ⟨23,13,4⟩,
  ⟨24,13,4⟩,
  ⟨26,13,4⟩,
  ⟨23,22,3⟩,
  ⟨24,18,3⟩,
  ⟨25,20,3⟩,
  ⟨26,20,3⟩,
  ⟨19,26,4⟩,
  ⟨21,25,4⟩,
  ⟨19,7,4⟩,
  ⟨21,8,4⟩]

def potentials : Array (Array Nat) := #[
  #[0,1,1,2,1,2,1,2,2,2,1,2,1,2,1,2,2,2,1,2,1,2,1,2,2,2,2],
  #[1,0,2,3,2,3,2,1,1,1,2,3,2,3,2,1,1,1,2,3,2,3,2,1,1,1,1],
  #[1,2,0,1,2,3,2,1,3,1,2,3,2,3,2,3,3,3,2,3,2,3,2,3,3,3,3],
  #[2,3,1,0,1,2,3,2,2,2,3,4,3,4,3,4,4,4,3,4,3,4,3,4,4,4,4],
  #[1,2,2,1,0,1,2,1,1,3,2,3,2,3,2,3,3,3,2,3,2,3,2,3,3,3,3],
  #[2,3,3,2,1,0,1,2,2,4,3,4,3,4,3,4,4,2,3,4,3,4,3,4,4,4,4],
  #[1,2,2,3,2,1,0,3,1,3,2,3,2,3,2,3,3,1,2,3,2,3,2,3,3,3,3],
  #[2,1,1,2,1,2,3,0,2,2,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,2],
  #[2,1,3,2,1,2,1,2,0,2,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,2],
  #[2,1,1,2,3,4,3,2,2,0,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,2],
  #[1,2,2,3,2,3,2,3,3,3,0,1,2,3,2,1,3,1,2,3,2,3,2,3,3,3,3],
  #[2,3,3,4,3,4,3,4,4,4,1,0,1,2,3,2,2,2,3,4,3,4,3,4,4,4,4],
  #[1,2,2,3,2,3,2,3,3,3,2,1,0,1,2,1,1,3,2,3,2,3,2,3,3,3,3],
  #[2,3,3,4,3,4,3,4,4,4,3,2,1,0,1,2,2,4,3,4,3,4,3,4,4,2,4],
  #[1,2,2,3,2,3,2,3,3,3,2,3,2,1,0,3,1,3,2,3,2,3,2,3,3,1,3],
  #[2,1,3,4,3,4,3,2,2,2,1,2,1,2,3,0,2,2,3,4,3,4,3,2,2,2,2],
  #[2,1,3,4,3,4,3,2,2,2,3,2,1,2,1,2,0,2,3,4,3,4,3,2,2,2,2],
  #[2,1,3,4,3,2,1,2,2,2,1,2,3,4,3,2,2,0,3,4,3,4,3,2,2,2,2],
  #[1,2,2,3,2,3,2,3,3,3,2,3,2,3,2,3,3,3,0,1,2,3,2,1,3,1,3],
  #[2,3,3,4,3,4,3,4,4,4,3,4,3,4,3,4,4,4,1,0,1,2,3,2,2,2,4],
  #[1,2,2,3,2,3,2,3,3,3,2,3,2,3,2,3,3,3,2,1,0,1,2,1,1,3,3],
  #[2,3,3,4,3,4,3,4,4,4,3,4,3,4,3,4,4,4,3,2,1,0,1,2,2,4,2],
  #[1,2,2,3,2,3,2,3,3,3,2,3,2,3,2,3,3,3,2,3,2,1,0,3,1,3,1],
  #[2,1,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,1,2,1,2,3,0,2,2,2],
  #[2,1,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,3,2,1,2,1,2,0,2,2],
  #[2,1,3,4,3,4,3,2,2,2,3,4,3,2,1,2,2,2,1,2,3,4,3,2,2,0,2],
  #[2,1,3,4,3,4,3,2,2,2,3,4,3,4,3,2,2,2,3,4,3,2,1,2,2,2,0]]


def data : Network where
  sites := 27
  inputs := 60
  slots := 227
  cost := 228
  batches := 682
  links := links
  demands := demands
  program := #[]
  coords := #[]
  potentials := potentials
  matching := []

private theorem priceRow0 : data.keyList.all (data.stepTest 0) = true := by decide
private theorem priceRow1 : data.keyList.all (data.stepTest 1) = true := by decide
private theorem priceRow2 : data.keyList.all (data.stepTest 2) = true := by decide
private theorem priceRow3 : data.keyList.all (data.stepTest 3) = true := by decide
private theorem priceRow4 : data.keyList.all (data.stepTest 4) = true := by decide
private theorem priceRow5 : data.keyList.all (data.stepTest 5) = true := by decide
private theorem priceRow6 : data.keyList.all (data.stepTest 6) = true := by decide
private theorem priceRow7 : data.keyList.all (data.stepTest 7) = true := by decide
private theorem priceRow8 : data.keyList.all (data.stepTest 8) = true := by decide
private theorem priceRow9 : data.keyList.all (data.stepTest 9) = true := by decide
private theorem priceRow10 : data.keyList.all (data.stepTest 10) = true := by decide
private theorem priceRow11 : data.keyList.all (data.stepTest 11) = true := by decide
private theorem priceRow12 : data.keyList.all (data.stepTest 12) = true := by decide
private theorem priceRow13 : data.keyList.all (data.stepTest 13) = true := by decide
private theorem priceRow14 : data.keyList.all (data.stepTest 14) = true := by decide
private theorem priceRow15 : data.keyList.all (data.stepTest 15) = true := by decide
private theorem priceRow16 : data.keyList.all (data.stepTest 16) = true := by decide
private theorem priceRow17 : data.keyList.all (data.stepTest 17) = true := by decide
private theorem priceRow18 : data.keyList.all (data.stepTest 18) = true := by decide
private theorem priceRow19 : data.keyList.all (data.stepTest 19) = true := by decide
private theorem priceRow20 : data.keyList.all (data.stepTest 20) = true := by decide
private theorem priceRow21 : data.keyList.all (data.stepTest 21) = true := by decide
private theorem priceRow22 : data.keyList.all (data.stepTest 22) = true := by decide
private theorem priceRow23 : data.keyList.all (data.stepTest 23) = true := by decide
private theorem priceRow24 : data.keyList.all (data.stepTest 24) = true := by decide
private theorem priceRow25 : data.keyList.all (data.stepTest 25) = true := by decide
private theorem priceRow26 : data.keyList.all (data.stepTest 26) = true := by decide

private theorem stepsChecked : ((List.range data.sites).all fun s => data.keyList.all (data.stepTest s)) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have hs' : s < 27 := List.mem_range.mp hs
  have choices : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 ∨ s=19 ∨ s=20 ∨ s=21 ∨ s=22 ∨ s=23 ∨ s=24 ∨ s=25 ∨ s=26 := by omega
  rcases choices with caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS | caseS <;> subst s
  · exact priceRow0
  · exact priceRow1
  · exact priceRow2
  · exact priceRow3
  · exact priceRow4
  · exact priceRow5
  · exact priceRow6
  · exact priceRow7
  · exact priceRow8
  · exact priceRow9
  · exact priceRow10
  · exact priceRow11
  · exact priceRow12
  · exact priceRow13
  · exact priceRow14
  · exact priceRow15
  · exact priceRow16
  · exact priceRow17
  · exact priceRow18
  · exact priceRow19
  · exact priceRow20
  · exact priceRow21
  · exact priceRow22
  · exact priceRow23
  · exact priceRow24
  · exact priceRow25
  · exact priceRow26

private theorem endsChecked : data.ids.all data.endpointTest = true := by decide
private theorem requestedPriceChecked : (data.ids.map data.price).sum = data.cost := by decide
private theorem capacityChecked : (data.links.map Edge.cap).sum = data.slots := by decide
private theorem simpleChecked : data.keyList.Nodup := by decide

theorem prices : data.PriceChecks :=
  ⟨stepsChecked, endsChecked, requestedPriceChecked, capacityChecked, simpleChecked⟩
#print axioms prices
end ThreeFans.Joined

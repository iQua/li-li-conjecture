import UnitSignedRows0
import UnitSignedRows1
import UnitSignedRows2
import UnitSignedRows3
import UnitSignedRows4
import UnitSignedRows5
import UnitSignedRows6
import UnitDataProgram
namespace ThreeFansUnit.Bipartite374
private def compressed (j : Nat) : ZRow × ZRow :=
  let block := j / 45
  (if block < 3 then (if block < 1 then (compactPart0 (j-0)) else (if block < 2 then (compactPart1 (j-45)) else (compactPart2 (j-90)))) else (if block < 5 then (if block < 4 then (compactPart3 (j-135)) else (compactPart4 (j-180))) else (if block < 6 then (compactPart5 (j-225)) else (compactPart6 (j-270)))))
def signed : SignedForms where
  args i :=
    if i < 60 then []
    else if i < 120 then [(i-60,1)]
    else if i < 574 then
      if i%2 = 0 then (compressed ((i-120)/2)).1 else [(i-1,1)]
    else if i < 634 then (compressed (227+i-574)).1
    else [(i-60,1)]
  spec i :=
    if i < 60 then [(i,1)]
    else if i < 120 then [(i-60,1)]
    else if i < 574 then (compressed ((i-120)/2)).2
    else if i < 634 then [(i-574,1)]
    else [(i-634,1)]
end ThreeFansUnit.Bipartite374

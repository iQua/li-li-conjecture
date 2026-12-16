import UnitFastProgram0
import UnitFastProgram1
import UnitFastProgram2
import UnitFastProgram3
import UnitFastProgram4
import UnitFastProgram5
import UnitFastProgram6
import UnitFastProgram7
import UnitFastProgram8
import UnitFastProgram9
import UnitFastProgram10
import UnitBase
namespace ThreeFansUnit.Bipartite374
def program (i : Nat) : Gate := let raw := i
  let slot := i / 64
  if i < 694 then (if slot < 5 then (if slot < 2 then (if slot < 1 then programPart0 (raw - 0) else programPart1 (raw - 64)) else (if slot < 3 then programPart2 (raw - 128) else (if slot < 4 then programPart3 (raw - 192) else programPart4 (raw - 256)))) else (if slot < 8 then (if slot < 6 then programPart5 (raw - 320) else (if slot < 7 then programPart6 (raw - 384) else programPart7 (raw - 448))) else (if slot < 9 then programPart8 (raw - 512) else (if slot < 10 then programPart9 (raw - 576) else programPart10 (raw - 640))))) else default
end ThreeFansUnit.Bipartite374

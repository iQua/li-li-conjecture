import UnitRotationDart0
import UnitRotationDart1
import UnitRotationDart2
import UnitRotationDart3
import UnitRotationDart4
import UnitRotationDart5
import UnitRotationDart6
import UnitRotationDart7
import UnitRotationDart8
import UnitRotationDart9
import UnitRotationDart10
import UnitRotationDart11
import UnitRotationDart12
import UnitRotationDart13
import UnitRotationDart14
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem actualAllDart : ∀ j < 1148, actualRotation.checksDart j = true := by
  apply coverChecks (blocks := 72) _ (by decide : 1148 ≤ 72*16)
  intro b
  have bound := b.isLt
  by_cases h36 : b.val < 36
  · by_cases h18 : b.val < 18
    · by_cases h9 : b.val < 9
      · by_cases h4 : b.val < 4
        · by_cases h2 : b.val < 2
          · by_cases h1 : b.val < 1
            · have value : b.val = 0 := by omega
              have eq : b = (0 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock0
            · have value : b.val = 1 := by omega
              have eq : b = (1 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock1
          · by_cases h3 : b.val < 3
            · have value : b.val = 2 := by omega
              have eq : b = (2 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock2
            · have value : b.val = 3 := by omega
              have eq : b = (3 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock3
        · by_cases h6 : b.val < 6
          · by_cases h5 : b.val < 5
            · have value : b.val = 4 := by omega
              have eq : b = (4 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock4
            · have value : b.val = 5 := by omega
              have eq : b = (5 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock5
          · by_cases h7 : b.val < 7
            · have value : b.val = 6 := by omega
              have eq : b = (6 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock6
            · by_cases h8 : b.val < 8
              · have value : b.val = 7 := by omega
                have eq : b = (7 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock7
              · have value : b.val = 8 := by omega
                have eq : b = (8 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock8
      · by_cases h13 : b.val < 13
        · by_cases h11 : b.val < 11
          · by_cases h10 : b.val < 10
            · have value : b.val = 9 := by omega
              have eq : b = (9 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock9
            · have value : b.val = 10 := by omega
              have eq : b = (10 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock10
          · by_cases h12 : b.val < 12
            · have value : b.val = 11 := by omega
              have eq : b = (11 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock11
            · have value : b.val = 12 := by omega
              have eq : b = (12 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock12
        · by_cases h15 : b.val < 15
          · by_cases h14 : b.val < 14
            · have value : b.val = 13 := by omega
              have eq : b = (13 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock13
            · have value : b.val = 14 := by omega
              have eq : b = (14 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock14
          · by_cases h16 : b.val < 16
            · have value : b.val = 15 := by omega
              have eq : b = (15 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock15
            · by_cases h17 : b.val < 17
              · have value : b.val = 16 := by omega
                have eq : b = (16 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock16
              · have value : b.val = 17 := by omega
                have eq : b = (17 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock17
    · by_cases h27 : b.val < 27
      · by_cases h22 : b.val < 22
        · by_cases h20 : b.val < 20
          · by_cases h19 : b.val < 19
            · have value : b.val = 18 := by omega
              have eq : b = (18 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock18
            · have value : b.val = 19 := by omega
              have eq : b = (19 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock19
          · by_cases h21 : b.val < 21
            · have value : b.val = 20 := by omega
              have eq : b = (20 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock20
            · have value : b.val = 21 := by omega
              have eq : b = (21 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock21
        · by_cases h24 : b.val < 24
          · by_cases h23 : b.val < 23
            · have value : b.val = 22 := by omega
              have eq : b = (22 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock22
            · have value : b.val = 23 := by omega
              have eq : b = (23 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock23
          · by_cases h25 : b.val < 25
            · have value : b.val = 24 := by omega
              have eq : b = (24 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock24
            · by_cases h26 : b.val < 26
              · have value : b.val = 25 := by omega
                have eq : b = (25 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock25
              · have value : b.val = 26 := by omega
                have eq : b = (26 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock26
      · by_cases h31 : b.val < 31
        · by_cases h29 : b.val < 29
          · by_cases h28 : b.val < 28
            · have value : b.val = 27 := by omega
              have eq : b = (27 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock27
            · have value : b.val = 28 := by omega
              have eq : b = (28 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock28
          · by_cases h30 : b.val < 30
            · have value : b.val = 29 := by omega
              have eq : b = (29 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock29
            · have value : b.val = 30 := by omega
              have eq : b = (30 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock30
        · by_cases h33 : b.val < 33
          · by_cases h32 : b.val < 32
            · have value : b.val = 31 := by omega
              have eq : b = (31 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock31
            · have value : b.val = 32 := by omega
              have eq : b = (32 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock32
          · by_cases h34 : b.val < 34
            · have value : b.val = 33 := by omega
              have eq : b = (33 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock33
            · by_cases h35 : b.val < 35
              · have value : b.val = 34 := by omega
                have eq : b = (34 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock34
              · have value : b.val = 35 := by omega
                have eq : b = (35 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock35
  · by_cases h54 : b.val < 54
    · by_cases h45 : b.val < 45
      · by_cases h40 : b.val < 40
        · by_cases h38 : b.val < 38
          · by_cases h37 : b.val < 37
            · have value : b.val = 36 := by omega
              have eq : b = (36 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock36
            · have value : b.val = 37 := by omega
              have eq : b = (37 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock37
          · by_cases h39 : b.val < 39
            · have value : b.val = 38 := by omega
              have eq : b = (38 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock38
            · have value : b.val = 39 := by omega
              have eq : b = (39 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock39
        · by_cases h42 : b.val < 42
          · by_cases h41 : b.val < 41
            · have value : b.val = 40 := by omega
              have eq : b = (40 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock40
            · have value : b.val = 41 := by omega
              have eq : b = (41 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock41
          · by_cases h43 : b.val < 43
            · have value : b.val = 42 := by omega
              have eq : b = (42 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock42
            · by_cases h44 : b.val < 44
              · have value : b.val = 43 := by omega
                have eq : b = (43 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock43
              · have value : b.val = 44 := by omega
                have eq : b = (44 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock44
      · by_cases h49 : b.val < 49
        · by_cases h47 : b.val < 47
          · by_cases h46 : b.val < 46
            · have value : b.val = 45 := by omega
              have eq : b = (45 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock45
            · have value : b.val = 46 := by omega
              have eq : b = (46 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock46
          · by_cases h48 : b.val < 48
            · have value : b.val = 47 := by omega
              have eq : b = (47 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock47
            · have value : b.val = 48 := by omega
              have eq : b = (48 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock48
        · by_cases h51 : b.val < 51
          · by_cases h50 : b.val < 50
            · have value : b.val = 49 := by omega
              have eq : b = (49 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock49
            · have value : b.val = 50 := by omega
              have eq : b = (50 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock50
          · by_cases h52 : b.val < 52
            · have value : b.val = 51 := by omega
              have eq : b = (51 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock51
            · by_cases h53 : b.val < 53
              · have value : b.val = 52 := by omega
                have eq : b = (52 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock52
              · have value : b.val = 53 := by omega
                have eq : b = (53 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock53
    · by_cases h63 : b.val < 63
      · by_cases h58 : b.val < 58
        · by_cases h56 : b.val < 56
          · by_cases h55 : b.val < 55
            · have value : b.val = 54 := by omega
              have eq : b = (54 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock54
            · have value : b.val = 55 := by omega
              have eq : b = (55 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock55
          · by_cases h57 : b.val < 57
            · have value : b.val = 56 := by omega
              have eq : b = (56 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock56
            · have value : b.val = 57 := by omega
              have eq : b = (57 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock57
        · by_cases h60 : b.val < 60
          · by_cases h59 : b.val < 59
            · have value : b.val = 58 := by omega
              have eq : b = (58 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock58
            · have value : b.val = 59 := by omega
              have eq : b = (59 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock59
          · by_cases h61 : b.val < 61
            · have value : b.val = 60 := by omega
              have eq : b = (60 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock60
            · by_cases h62 : b.val < 62
              · have value : b.val = 61 := by omega
                have eq : b = (61 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock61
              · have value : b.val = 62 := by omega
                have eq : b = (62 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock62
      · by_cases h67 : b.val < 67
        · by_cases h65 : b.val < 65
          · by_cases h64 : b.val < 64
            · have value : b.val = 63 := by omega
              have eq : b = (63 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock63
            · have value : b.val = 64 := by omega
              have eq : b = (64 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock64
          · by_cases h66 : b.val < 66
            · have value : b.val = 65 := by omega
              have eq : b = (65 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock65
            · have value : b.val = 66 := by omega
              have eq : b = (66 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock66
        · by_cases h69 : b.val < 69
          · by_cases h68 : b.val < 68
            · have value : b.val = 67 := by omega
              have eq : b = (67 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock67
            · have value : b.val = 68 := by omega
              have eq : b = (68 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock68
          · by_cases h70 : b.val < 70
            · have value : b.val = 69 := by omega
              have eq : b = (69 : Fin 72) := Fin.ext value
              subst b
              exact rotationDartBlock69
            · by_cases h71 : b.val < 71
              · have value : b.val = 70 := by omega
                have eq : b = (70 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock70
              · have value : b.val = 71 := by omega
                have eq : b = (71 : Fin 72) := Fin.ext value
                subst b
                exact rotationDartBlock71

end ThreeFansUnit.Bipartite374


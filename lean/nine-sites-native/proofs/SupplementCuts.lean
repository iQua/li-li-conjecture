import SupplementPoint

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace NineSites.Supplement
open Topo

/- The kernel checks two sign patterns at a time to limit peak memory. -/
private theorem pair0 : part 0 2 = true := by decide +kernel
private theorem pair2 : part 2 4 = true := by decide +kernel
private theorem pair4 : part 4 6 = true := by decide +kernel
private theorem pair6 : part 6 8 = true := by decide +kernel
private theorem pair8 : part 8 10 = true := by decide +kernel
private theorem pair10 : part 10 12 = true := by decide +kernel
private theorem pair12 : part 12 14 = true := by decide +kernel
private theorem pair14 : part 14 16 = true := by decide +kernel
private theorem pair16 : part 16 18 = true := by decide +kernel
private theorem pair18 : part 18 20 = true := by decide +kernel
private theorem pair20 : part 20 22 = true := by decide +kernel
private theorem pair22 : part 22 24 = true := by decide +kernel
private theorem pair24 : part 24 26 = true := by decide +kernel
private theorem pair26 : part 26 28 = true := by decide +kernel
private theorem pair28 : part 28 30 = true := by decide +kernel
private theorem pair30 : part 30 32 = true := by decide +kernel
private theorem pair32 : part 32 34 = true := by decide +kernel
private theorem pair34 : part 34 36 = true := by decide +kernel
private theorem pair36 : part 36 38 = true := by decide +kernel
private theorem pair38 : part 38 40 = true := by decide +kernel
private theorem pair40 : part 40 42 = true := by decide +kernel
private theorem pair42 : part 42 44 = true := by decide +kernel
private theorem pair44 : part 44 46 = true := by decide +kernel
private theorem pair46 : part 46 48 = true := by decide +kernel
private theorem pair48 : part 48 50 = true := by decide +kernel
private theorem pair50 : part 50 52 = true := by decide +kernel
private theorem pair52 : part 52 54 = true := by decide +kernel
private theorem pair54 : part 54 56 = true := by decide +kernel
private theorem pair56 : part 56 58 = true := by decide +kernel
private theorem pair58 : part 58 60 = true := by decide +kernel
private theorem pair60 : part 60 62 = true := by decide +kernel
private theorem pair62 : part 62 64 = true := by decide +kernel
private theorem pair64 : part 64 66 = true := by decide +kernel
private theorem pair66 : part 66 68 = true := by decide +kernel
private theorem pair68 : part 68 70 = true := by decide +kernel
private theorem pair70 : part 70 72 = true := by decide +kernel
private theorem pair72 : part 72 74 = true := by decide +kernel
private theorem pair74 : part 74 76 = true := by decide +kernel
private theorem pair76 : part 76 78 = true := by decide +kernel
private theorem pair78 : part 78 80 = true := by decide +kernel
private theorem pair80 : part 80 82 = true := by decide +kernel
private theorem pair82 : part 82 84 = true := by decide +kernel
private theorem pair84 : part 84 86 = true := by decide +kernel
private theorem pair86 : part 86 88 = true := by decide +kernel
private theorem pair88 : part 88 90 = true := by decide +kernel
private theorem pair90 : part 90 92 = true := by decide +kernel
private theorem pair92 : part 92 94 = true := by decide +kernel
private theorem pair94 : part 94 96 = true := by decide +kernel
private theorem pair96 : part 96 98 = true := by decide +kernel
private theorem pair98 : part 98 100 = true := by decide +kernel
private theorem pair100 : part 100 102 = true := by decide +kernel
private theorem pair102 : part 102 104 = true := by decide +kernel
private theorem pair104 : part 104 106 = true := by decide +kernel
private theorem pair106 : part 106 108 = true := by decide +kernel
private theorem pair108 : part 108 110 = true := by decide +kernel
private theorem pair110 : part 110 112 = true := by decide +kernel
private theorem pair112 : part 112 114 = true := by decide +kernel
private theorem pair114 : part 114 116 = true := by decide +kernel
private theorem pair116 : part 116 118 = true := by decide +kernel
private theorem pair118 : part 118 120 = true := by decide +kernel
private theorem pair120 : part 120 122 = true := by decide +kernel
private theorem pair122 : part 122 124 = true := by decide +kernel
private theorem pair124 : part 124 126 = true := by decide +kernel
private theorem pair126 : part 126 128 = true := by decide +kernel
private theorem pair128 : part 128 130 = true := by decide +kernel
private theorem pair130 : part 130 132 = true := by decide +kernel
private theorem pair132 : part 132 134 = true := by decide +kernel
private theorem pair134 : part 134 136 = true := by decide +kernel
private theorem pair136 : part 136 138 = true := by decide +kernel
private theorem pair138 : part 138 140 = true := by decide +kernel
private theorem pair140 : part 140 142 = true := by decide +kernel
private theorem pair142 : part 142 144 = true := by decide +kernel
private theorem pair144 : part 144 146 = true := by decide +kernel
private theorem pair146 : part 146 148 = true := by decide +kernel
private theorem pair148 : part 148 150 = true := by decide +kernel
private theorem pair150 : part 150 152 = true := by decide +kernel
private theorem pair152 : part 152 154 = true := by decide +kernel
private theorem pair154 : part 154 156 = true := by decide +kernel
private theorem pair156 : part 156 158 = true := by decide +kernel
private theorem pair158 : part 158 160 = true := by decide +kernel
private theorem pair160 : part 160 162 = true := by decide +kernel
private theorem pair162 : part 162 164 = true := by decide +kernel
private theorem pair164 : part 164 166 = true := by decide +kernel
private theorem pair166 : part 166 168 = true := by decide +kernel
private theorem pair168 : part 168 170 = true := by decide +kernel
private theorem pair170 : part 170 172 = true := by decide +kernel
private theorem pair172 : part 172 174 = true := by decide +kernel
private theorem pair174 : part 174 176 = true := by decide +kernel
private theorem pair176 : part 176 178 = true := by decide +kernel
private theorem pair178 : part 178 180 = true := by decide +kernel
private theorem pair180 : part 180 182 = true := by decide +kernel
private theorem pair182 : part 182 184 = true := by decide +kernel
private theorem pair184 : part 184 186 = true := by decide +kernel
private theorem pair186 : part 186 188 = true := by decide +kernel
private theorem pair188 : part 188 190 = true := by decide +kernel
private theorem pair190 : part 190 192 = true := by decide +kernel
private theorem pair192 : part 192 194 = true := by decide +kernel
private theorem pair194 : part 194 196 = true := by decide +kernel
private theorem pair196 : part 196 198 = true := by decide +kernel
private theorem pair198 : part 198 200 = true := by decide +kernel
private theorem pair200 : part 200 202 = true := by decide +kernel
private theorem pair202 : part 202 204 = true := by decide +kernel
private theorem pair204 : part 204 206 = true := by decide +kernel
private theorem pair206 : part 206 208 = true := by decide +kernel
private theorem pair208 : part 208 210 = true := by decide +kernel
private theorem pair210 : part 210 212 = true := by decide +kernel
private theorem pair212 : part 212 214 = true := by decide +kernel
private theorem pair214 : part 214 216 = true := by decide +kernel
private theorem pair216 : part 216 218 = true := by decide +kernel
private theorem pair218 : part 218 220 = true := by decide +kernel
private theorem pair220 : part 220 222 = true := by decide +kernel
private theorem pair222 : part 222 224 = true := by decide +kernel
private theorem pair224 : part 224 226 = true := by decide +kernel
private theorem pair226 : part 226 228 = true := by decide +kernel
private theorem pair228 : part 228 230 = true := by decide +kernel
private theorem pair230 : part 230 232 = true := by decide +kernel
private theorem pair232 : part 232 234 = true := by decide +kernel
private theorem pair234 : part 234 236 = true := by decide +kernel
private theorem pair236 : part 236 238 = true := by decide +kernel
private theorem pair238 : part 238 240 = true := by decide +kernel
private theorem pair240 : part 240 242 = true := by decide +kernel
private theorem pair242 : part 242 244 = true := by decide +kernel
private theorem pair244 : part 244 246 = true := by decide +kernel
private theorem pair246 : part 246 248 = true := by decide +kernel
private theorem pair248 : part 248 250 = true := by decide +kernel
private theorem pair250 : part 250 252 = true := by decide +kernel
private theorem pair252 : part 252 254 = true := by decide +kernel
private theorem pair254 : part 254 256 = true := by decide +kernel

theorem allPatterns0 (hend : (cutPoints.drop 256).all covered = true) :
    (cutPoints.drop 0).all covered = true := by
  apply combine (by decide : 0 ≤ 2) pair0
  apply combine (by decide : 2 ≤ 4) pair2
  apply combine (by decide : 4 ≤ 6) pair4
  apply combine (by decide : 6 ≤ 8) pair6
  apply combine (by decide : 8 ≤ 10) pair8
  apply combine (by decide : 10 ≤ 12) pair10
  apply combine (by decide : 12 ≤ 14) pair12
  apply combine (by decide : 14 ≤ 16) pair14
  apply combine (by decide : 16 ≤ 18) pair16
  apply combine (by decide : 18 ≤ 20) pair18
  apply combine (by decide : 20 ≤ 22) pair20
  apply combine (by decide : 22 ≤ 24) pair22
  apply combine (by decide : 24 ≤ 26) pair24
  apply combine (by decide : 26 ≤ 28) pair26
  apply combine (by decide : 28 ≤ 30) pair28
  apply combine (by decide : 30 ≤ 32) pair30
  apply combine (by decide : 32 ≤ 34) pair32
  apply combine (by decide : 34 ≤ 36) pair34
  apply combine (by decide : 36 ≤ 38) pair36
  apply combine (by decide : 38 ≤ 40) pair38
  apply combine (by decide : 40 ≤ 42) pair40
  apply combine (by decide : 42 ≤ 44) pair42
  apply combine (by decide : 44 ≤ 46) pair44
  apply combine (by decide : 46 ≤ 48) pair46
  apply combine (by decide : 48 ≤ 50) pair48
  apply combine (by decide : 50 ≤ 52) pair50
  apply combine (by decide : 52 ≤ 54) pair52
  apply combine (by decide : 54 ≤ 56) pair54
  apply combine (by decide : 56 ≤ 58) pair56
  apply combine (by decide : 58 ≤ 60) pair58
  apply combine (by decide : 60 ≤ 62) pair60
  apply combine (by decide : 62 ≤ 64) pair62
  apply combine (by decide : 64 ≤ 66) pair64
  apply combine (by decide : 66 ≤ 68) pair66
  apply combine (by decide : 68 ≤ 70) pair68
  apply combine (by decide : 70 ≤ 72) pair70
  apply combine (by decide : 72 ≤ 74) pair72
  apply combine (by decide : 74 ≤ 76) pair74
  apply combine (by decide : 76 ≤ 78) pair76
  apply combine (by decide : 78 ≤ 80) pair78
  apply combine (by decide : 80 ≤ 82) pair80
  apply combine (by decide : 82 ≤ 84) pair82
  apply combine (by decide : 84 ≤ 86) pair84
  apply combine (by decide : 86 ≤ 88) pair86
  apply combine (by decide : 88 ≤ 90) pair88
  apply combine (by decide : 90 ≤ 92) pair90
  apply combine (by decide : 92 ≤ 94) pair92
  apply combine (by decide : 94 ≤ 96) pair94
  apply combine (by decide : 96 ≤ 98) pair96
  apply combine (by decide : 98 ≤ 100) pair98
  apply combine (by decide : 100 ≤ 102) pair100
  apply combine (by decide : 102 ≤ 104) pair102
  apply combine (by decide : 104 ≤ 106) pair104
  apply combine (by decide : 106 ≤ 108) pair106
  apply combine (by decide : 108 ≤ 110) pair108
  apply combine (by decide : 110 ≤ 112) pair110
  apply combine (by decide : 112 ≤ 114) pair112
  apply combine (by decide : 114 ≤ 116) pair114
  apply combine (by decide : 116 ≤ 118) pair116
  apply combine (by decide : 118 ≤ 120) pair118
  apply combine (by decide : 120 ≤ 122) pair120
  apply combine (by decide : 122 ≤ 124) pair122
  apply combine (by decide : 124 ≤ 126) pair124
  apply combine (by decide : 126 ≤ 128) pair126
  apply combine (by decide : 128 ≤ 130) pair128
  apply combine (by decide : 130 ≤ 132) pair130
  apply combine (by decide : 132 ≤ 134) pair132
  apply combine (by decide : 134 ≤ 136) pair134
  apply combine (by decide : 136 ≤ 138) pair136
  apply combine (by decide : 138 ≤ 140) pair138
  apply combine (by decide : 140 ≤ 142) pair140
  apply combine (by decide : 142 ≤ 144) pair142
  apply combine (by decide : 144 ≤ 146) pair144
  apply combine (by decide : 146 ≤ 148) pair146
  apply combine (by decide : 148 ≤ 150) pair148
  apply combine (by decide : 150 ≤ 152) pair150
  apply combine (by decide : 152 ≤ 154) pair152
  apply combine (by decide : 154 ≤ 156) pair154
  apply combine (by decide : 156 ≤ 158) pair156
  apply combine (by decide : 158 ≤ 160) pair158
  apply combine (by decide : 160 ≤ 162) pair160
  apply combine (by decide : 162 ≤ 164) pair162
  apply combine (by decide : 164 ≤ 166) pair164
  apply combine (by decide : 166 ≤ 168) pair166
  apply combine (by decide : 168 ≤ 170) pair168
  apply combine (by decide : 170 ≤ 172) pair170
  apply combine (by decide : 172 ≤ 174) pair172
  apply combine (by decide : 174 ≤ 176) pair174
  apply combine (by decide : 176 ≤ 178) pair176
  apply combine (by decide : 178 ≤ 180) pair178
  apply combine (by decide : 180 ≤ 182) pair180
  apply combine (by decide : 182 ≤ 184) pair182
  apply combine (by decide : 184 ≤ 186) pair184
  apply combine (by decide : 186 ≤ 188) pair186
  apply combine (by decide : 188 ≤ 190) pair188
  apply combine (by decide : 190 ≤ 192) pair190
  apply combine (by decide : 192 ≤ 194) pair192
  apply combine (by decide : 194 ≤ 196) pair194
  apply combine (by decide : 196 ≤ 198) pair196
  apply combine (by decide : 198 ≤ 200) pair198
  apply combine (by decide : 200 ≤ 202) pair200
  apply combine (by decide : 202 ≤ 204) pair202
  apply combine (by decide : 204 ≤ 206) pair204
  apply combine (by decide : 206 ≤ 208) pair206
  apply combine (by decide : 208 ≤ 210) pair208
  apply combine (by decide : 210 ≤ 212) pair210
  apply combine (by decide : 212 ≤ 214) pair212
  apply combine (by decide : 214 ≤ 216) pair214
  apply combine (by decide : 216 ≤ 218) pair216
  apply combine (by decide : 218 ≤ 220) pair218
  apply combine (by decide : 220 ≤ 222) pair220
  apply combine (by decide : 222 ≤ 224) pair222
  apply combine (by decide : 224 ≤ 226) pair224
  apply combine (by decide : 226 ≤ 228) pair226
  apply combine (by decide : 228 ≤ 230) pair228
  apply combine (by decide : 230 ≤ 232) pair230
  apply combine (by decide : 232 ≤ 234) pair232
  apply combine (by decide : 234 ≤ 236) pair234
  apply combine (by decide : 236 ≤ 238) pair236
  apply combine (by decide : 238 ≤ 240) pair238
  apply combine (by decide : 240 ≤ 242) pair240
  apply combine (by decide : 242 ≤ 244) pair242
  apply combine (by decide : 244 ≤ 246) pair244
  apply combine (by decide : 246 ≤ 248) pair246
  apply combine (by decide : 248 ≤ 250) pair248
  apply combine (by decide : 250 ≤ 252) pair250
  apply combine (by decide : 252 ≤ 254) pair252
  apply combine (by decide : 254 ≤ 256) pair254
  exact hend

/-- The extraction at the supplementary point. -/
theorem extracted : pointOk tab 2 matchCopy point = true ∧ ∀ k < 2, tab k ∈ Certified :=
  ⟨checked (allPatterns0 last), prices⟩

#print axioms extracted

end NineSites.Supplement

import Code21Kernel
namespace Code21Locality
open Code21Kernel

-- Index order is the actual gate order, not an invented embedding.
def sites : List String := ["Z", "4", "23", "5", "7", "14", "v", "8", "M", "10", "12", "11", "15", "M'", "17", "u", "18", "2", "13", "20", "21"]
def hs : List Nat := [0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 14]
def edges : List (Nat × Nat) := [(15,17), (2,6), (15,18), (5,6), (0,2), (0,1), (0,8), (1,4), (16,20), (1,3), (19,20), (3,5), (3,8), (13,19), (4,7), (14,16), (4,9), (12,16), (7,8), (13,14), (7,11), (10,14), (8,10), (8,9), (12,13), (9,18), (5,12), (9,11), (10,12), (11,13), (18,19), (14,15), (6,15), (8,15), (11,17), (6,7), (2,10), (6,13)]
def demands : List (Nat × Nat) := [(0,17), (0,20), (0,13), (1,15), (6,20), (3,17), (2,19), (5,18), (4,16)]

-- Slots 0--8 are demand outputs and also name their native inputs.
-- Slots 9--46 each identify one physical wire.
structure Op where
  slot : Nat
  site : Nat
  terms : List (Nat × Nat)

def p0 : Op := ⟨13, 0, [(3,1), (2,2)]⟩
def p1 : Op := ⟨14, 0, [(1,0), (1,1), (1,2)]⟩
def p2 : Op := ⟨15, 0, [(1,0), (3,1), (3,2)]⟩
def p3 : Op := ⟨16, 1, [(3,3), (1,14)]⟩
def p4 : Op := ⟨18, 1, [(1,3), (1,14)]⟩
def p5 : Op := ⟨10, 2, [(2,13), (3,6)]⟩
def p6 : Op := ⟨45, 2, [(3,13), (3,6)]⟩
def p7 : Op := ⟨20, 3, [(2,18), (1,5)]⟩
def p8 : Op := ⟨21, 3, [(3,18), (1,5)]⟩
def p9 : Op := ⟨23, 4, [(1,16), (3,8)]⟩
def p10 : Op := ⟨25, 4, [(1,16), (1,8)]⟩
def p11 : Op := ⟨35, 5, [(1,20), (1,7)]⟩
def p12 : Op := ⟨12, 5, [(3,20), (1,7)]⟩
def p13 : Op := ⟨44, 6, [(3,10), (1,4), (3,12)]⟩
def p14 : Op := ⟨41, 6, [(1,10), (2,4), (3,12)]⟩
def p15 : Op := ⟨46, 6, [(3,10), (3,4)]⟩
def p16 : Op := ⟨27, 7, [(1,23), (3,44)]⟩
def p17 : Op := ⟨29, 7, [(1,23), (2,44)]⟩
def p18 : Op := ⟨42, 8, [(3,15), (3,21)]⟩
def p19 : Op := ⟨31, 8, [(3,15), (1,21), (2,27)]⟩
def p20 : Op := ⟨32, 8, [(3,15), (1,21), (1,27)]⟩
def p21 : Op := ⟨34, 9, [(1,32), (3,25)]⟩
def p22 : Op := ⟨36, 9, [(3,32), (1,25)]⟩
def p23 : Op := ⟨37, 10, [(2,45), (3,31)]⟩
def p24 : Op := ⟨30, 10, [(1,45), (3,31)]⟩
def p25 : Op := ⟨43, 11, [(3,36), (3,29)]⟩
def p26 : Op := ⟨38, 11, [(2,36), (1,29)]⟩
def p27 : Op := ⟨33, 12, [(3,35), (1,37)]⟩
def p28 : Op := ⟨26, 12, [(1,35), (3,37)]⟩
def p29 : Op := ⟨2, 13, [(1,46), (1,38), (3,33)]⟩
def p30 : Op := ⟨22, 13, [(2,46), (1,38), (3,33)]⟩
def p31 : Op := ⟨28, 13, [(3,38), (3,33)]⟩
def p32 : Op := ⟨24, 14, [(3,28), (2,30)]⟩
def p33 : Op := ⟨40, 14, [(1,28), (1,30)]⟩
def p34 : Op := ⟨9, 15, [(1,40), (1,41), (1,42)]⟩
def p35 : Op := ⟨3, 15, [(1,40), (1,41), (2,42)]⟩
def p36 : Op := ⟨11, 15, [(1,40), (2,41)]⟩
def p37 : Op := ⟨17, 16, [(2,24), (3,26)]⟩
def p38 : Op := ⟨8, 16, [(1,24), (1,26)]⟩
def p39 : Op := ⟨0, 17, [(1,9), (1,43)]⟩
def p40 : Op := ⟨5, 17, [(1,9), (2,43)]⟩
def p41 : Op := ⟨39, 18, [(2,34), (2,11)]⟩
def p42 : Op := ⟨7, 18, [(2,34), (1,11)]⟩
def p43 : Op := ⟨19, 19, [(1,39), (1,22)]⟩
def p44 : Op := ⟨6, 19, [(2,39), (3,22)]⟩
def p45 : Op := ⟨4, 20, [(2,17), (2,19)]⟩
def p46 : Op := ⟨1, 20, [(2,17), (3,19)]⟩
def ops : List Op := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46]

def inValid (v : Nat) (term : Nat × Nat) : Bool :=
  let (coef, k) := term
  (coef == 1 || coef == 2 || coef == 3) &&
  if k < 9 then
    (demands[k]?.map Prod.fst) == some v
  else
    match edges[k-9]? with
    | none => false
    | some (s,t) => t == v && decide ((hs[s]?.getD 99) < (hs[v]?.getD 0))

def outValid (op : Op) : Bool :=
  if op.slot < 9 then (demands[op.slot]?.map Prod.snd) == some op.site else
    (edges[op.slot-9]?.map Prod.fst) == some op.site

def ready : List Nat → List Op → Bool
  | _, [] => true
  | earlier, op :: rest =>
    op.terms.all (fun t => if t.2 < 9 then true else earlier.contains t.2) &&
    ready (op.slot :: earlier) rest

def valid : Bool :=
  sites.length == 21 && demands.length == 9 && edges.length == 38 &&
  ops.length == 47 &&
  (List.range 47).all (fun s => (ops.filter (fun op => op.slot == s)).length == 1) &&
  ops.all (fun op => outValid op && !(op.terms.isEmpty) && op.terms.all (inValid op.site)) &&
  ready [] ops &&
  edges.all (fun (s,t) => decide (s < 21) && decide (t < 21) &&
    decide ((hs[s]?.getD 99) < (hs[t]?.getD 0)) &&
    (edges.filter (fun (a,b) => (s == a && t == b) || (s == b && t == a))).length == 1)

theorem locality : valid = true := by rfl

def evalZero : F4E := (.sum (.var 0) (.var 0), .sum (.var 0) (.var 0))

def readOut (k : Nat) : List (Nat × F4E) → F4E
  | [] => evalZero
  | (id, e) :: rest => if k = id then e else readOut k rest

def termValue (st : List (Nat × F4E)) (t : Nat × Nat) : F4E :=
  let a := if t.2 < 9 then mkIn t.2 else readOut t.2 st
  if t.1 = 2 then m2 a else if t.1 = 3 then m3 a else a

def operationValue (st : List (Nat × F4E)) : List (Nat × Nat) → F4E
  | [] => evalZero
  | t :: ts => ts.foldl (fun acc q => a4 acc (termValue st q)) (termValue st t)

def runOp (st : List (Nat × F4E)) (op : Op) : List (Nat × F4E) :=
  (op.slot, operationValue st op.terms) :: st
def snap0 : List (Nat × F4E) := []
def r13 : F4E := a4 (m3 (mkIn 1)) (m2 (mkIn 2))
def snap1 : List (Nat × F4E) := (13, r13) :: snap0
private theorem step0 : runOp snap0 p0 = snap1 := by rfl
def r14 : F4E := a4 (a4 (mkIn 0) (mkIn 1)) (mkIn 2)
def snap2 : List (Nat × F4E) := (14, r14) :: snap1
private theorem step1 : runOp snap1 p1 = snap2 := by rfl
def r15 : F4E := a4 (a4 (mkIn 0) (m3 (mkIn 1))) (m3 (mkIn 2))
def snap3 : List (Nat × F4E) := (15, r15) :: snap2
private theorem step2 : runOp snap2 p2 = snap3 := by rfl
def r16 : F4E := a4 (m3 (mkIn 3)) r14
def snap4 : List (Nat × F4E) := (16, r16) :: snap3
private theorem step3 : runOp snap3 p3 = snap4 := by rfl
def r18 : F4E := a4 (mkIn 3) r14
def snap5 : List (Nat × F4E) := (18, r18) :: snap4
private theorem step4 : runOp snap4 p4 = snap5 := by rfl
def r10 : F4E := a4 (m2 r13) (m3 (mkIn 6))
def snap6 : List (Nat × F4E) := (10, r10) :: snap5
private theorem step5 : runOp snap5 p5 = snap6 := by rfl
def r45 : F4E := a4 (m3 r13) (m3 (mkIn 6))
def snap7 : List (Nat × F4E) := (45, r45) :: snap6
private theorem step6 : runOp snap6 p6 = snap7 := by rfl
def r20 : F4E := a4 (m2 r18) (mkIn 5)
def snap8 : List (Nat × F4E) := (20, r20) :: snap7
private theorem step7 : runOp snap7 p7 = snap8 := by rfl
def r21 : F4E := a4 (m3 r18) (mkIn 5)
def snap9 : List (Nat × F4E) := (21, r21) :: snap8
private theorem step8 : runOp snap8 p8 = snap9 := by rfl
def r23 : F4E := a4 r16 (m3 (mkIn 8))
def snap10 : List (Nat × F4E) := (23, r23) :: snap9
private theorem step9 : runOp snap9 p9 = snap10 := by rfl
def r25 : F4E := a4 r16 (mkIn 8)
def snap11 : List (Nat × F4E) := (25, r25) :: snap10
private theorem step10 : runOp snap10 p10 = snap11 := by rfl
def r35 : F4E := a4 r20 (mkIn 7)
def snap12 : List (Nat × F4E) := (35, r35) :: snap11
private theorem step11 : runOp snap11 p11 = snap12 := by rfl
def r12 : F4E := a4 (m3 r20) (mkIn 7)
def snap13 : List (Nat × F4E) := (12, r12) :: snap12
private theorem step12 : runOp snap12 p12 = snap13 := by rfl
def r44 : F4E := a4 (a4 (m3 r10) (mkIn 4)) (m3 r12)
def snap14 : List (Nat × F4E) := (44, r44) :: snap13
private theorem step13 : runOp snap13 p13 = snap14 := by rfl
def r41 : F4E := a4 (a4 r10 (m2 (mkIn 4))) (m3 r12)
def snap15 : List (Nat × F4E) := (41, r41) :: snap14
private theorem step14 : runOp snap14 p14 = snap15 := by rfl
def r46 : F4E := a4 (m3 r10) (m3 (mkIn 4))
def snap16 : List (Nat × F4E) := (46, r46) :: snap15
private theorem step15 : runOp snap15 p15 = snap16 := by rfl
def r27 : F4E := a4 r23 (m3 r44)
def snap17 : List (Nat × F4E) := (27, r27) :: snap16
private theorem step16 : runOp snap16 p16 = snap17 := by rfl
def r29 : F4E := a4 r23 (m2 r44)
def snap18 : List (Nat × F4E) := (29, r29) :: snap17
private theorem step17 : runOp snap17 p17 = snap18 := by rfl
def r42 : F4E := a4 (m3 r15) (m3 r21)
def snap19 : List (Nat × F4E) := (42, r42) :: snap18
private theorem step18 : runOp snap18 p18 = snap19 := by rfl
def r31 : F4E := a4 (a4 (m3 r15) r21) (m2 r27)
def snap20 : List (Nat × F4E) := (31, r31) :: snap19
private theorem step19 : runOp snap19 p19 = snap20 := by rfl
def r32 : F4E := a4 (a4 (m3 r15) r21) r27
def snap21 : List (Nat × F4E) := (32, r32) :: snap20
private theorem step20 : runOp snap20 p20 = snap21 := by rfl
def r34 : F4E := a4 r32 (m3 r25)
def snap22 : List (Nat × F4E) := (34, r34) :: snap21
private theorem step21 : runOp snap21 p21 = snap22 := by rfl
def r36 : F4E := a4 (m3 r32) r25
def snap23 : List (Nat × F4E) := (36, r36) :: snap22
private theorem step22 : runOp snap22 p22 = snap23 := by rfl
def r37 : F4E := a4 (m2 r45) (m3 r31)
def snap24 : List (Nat × F4E) := (37, r37) :: snap23
private theorem step23 : runOp snap23 p23 = snap24 := by rfl
def r30 : F4E := a4 r45 (m3 r31)
def snap25 : List (Nat × F4E) := (30, r30) :: snap24
private theorem step24 : runOp snap24 p24 = snap25 := by rfl
def r43 : F4E := a4 (m3 r36) (m3 r29)
def snap26 : List (Nat × F4E) := (43, r43) :: snap25
private theorem step25 : runOp snap25 p25 = snap26 := by rfl
def r38 : F4E := a4 (m2 r36) r29
def snap27 : List (Nat × F4E) := (38, r38) :: snap26
private theorem step26 : runOp snap26 p26 = snap27 := by rfl
def r33 : F4E := a4 (m3 r35) r37
def snap28 : List (Nat × F4E) := (33, r33) :: snap27
private theorem step27 : runOp snap27 p27 = snap28 := by rfl
def r26 : F4E := a4 r35 (m3 r37)
def snap29 : List (Nat × F4E) := (26, r26) :: snap28
private theorem step28 : runOp snap28 p28 = snap29 := by rfl
def r2 : F4E := a4 (a4 r46 r38) (m3 r33)
def snap30 : List (Nat × F4E) := (2, r2) :: snap29
private theorem step29 : runOp snap29 p29 = snap30 := by rfl
def r22 : F4E := a4 (a4 (m2 r46) r38) (m3 r33)
def snap31 : List (Nat × F4E) := (22, r22) :: snap30
private theorem step30 : runOp snap30 p30 = snap31 := by rfl
def r28 : F4E := a4 (m3 r38) (m3 r33)
def snap32 : List (Nat × F4E) := (28, r28) :: snap31
private theorem step31 : runOp snap31 p31 = snap32 := by rfl
def r24 : F4E := a4 (m3 r28) (m2 r30)
def snap33 : List (Nat × F4E) := (24, r24) :: snap32
private theorem step32 : runOp snap32 p32 = snap33 := by rfl
def r40 : F4E := a4 r28 r30
def snap34 : List (Nat × F4E) := (40, r40) :: snap33
private theorem step33 : runOp snap33 p33 = snap34 := by rfl
def r9 : F4E := a4 (a4 r40 r41) r42
def snap35 : List (Nat × F4E) := (9, r9) :: snap34
private theorem step34 : runOp snap34 p34 = snap35 := by rfl
def r3 : F4E := a4 (a4 r40 r41) (m2 r42)
def snap36 : List (Nat × F4E) := (3, r3) :: snap35
private theorem step35 : runOp snap35 p35 = snap36 := by rfl
def r11 : F4E := a4 r40 (m2 r41)
def snap37 : List (Nat × F4E) := (11, r11) :: snap36
private theorem step36 : runOp snap36 p36 = snap37 := by rfl
def r17 : F4E := a4 (m2 r24) (m3 r26)
def snap38 : List (Nat × F4E) := (17, r17) :: snap37
private theorem step37 : runOp snap37 p37 = snap38 := by rfl
def r8 : F4E := a4 r24 r26
def snap39 : List (Nat × F4E) := (8, r8) :: snap38
private theorem step38 : runOp snap38 p38 = snap39 := by rfl
def r0 : F4E := a4 r9 r43
def snap40 : List (Nat × F4E) := (0, r0) :: snap39
private theorem step39 : runOp snap39 p39 = snap40 := by rfl
def r5 : F4E := a4 r9 (m2 r43)
def snap41 : List (Nat × F4E) := (5, r5) :: snap40
private theorem step40 : runOp snap40 p40 = snap41 := by rfl
def r39 : F4E := a4 (m2 r34) (m2 r11)
def snap42 : List (Nat × F4E) := (39, r39) :: snap41
private theorem step41 : runOp snap41 p41 = snap42 := by rfl
def r7 : F4E := a4 (m2 r34) r11
def snap43 : List (Nat × F4E) := (7, r7) :: snap42
private theorem step42 : runOp snap42 p42 = snap43 := by rfl
def r19 : F4E := a4 r39 r22
def snap44 : List (Nat × F4E) := (19, r19) :: snap43
private theorem step43 : runOp snap43 p43 = snap44 := by rfl
def r6 : F4E := a4 (m2 r39) (m3 r22)
def snap45 : List (Nat × F4E) := (6, r6) :: snap44
private theorem step44 : runOp snap44 p44 = snap45 := by rfl
def r4 : F4E := a4 (m2 r17) (m2 r19)
def snap46 : List (Nat × F4E) := (4, r4) :: snap45
private theorem step45 : runOp snap45 p45 = snap46 := by rfl
def r1 : F4E := a4 (m2 r17) (m3 r19)
def snap47 : List (Nat × F4E) := (1, r1) :: snap46
private theorem step46 : runOp snap46 p46 = snap47 := by rfl
def replay : List (Nat × F4E) := ops.foldl runOp snap0
private theorem replayAt : replay = snap47 := by
  unfold replay ops
  simp only [List.foldl_cons, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, step45, step46, List.foldl_nil]

def replayDeliveries : List F4E := (List.range 9).map (fun k => readOut k replay)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem replayIsExact : replayDeliveries = outputs := by
  unfold replayDeliveries
  rw [replayAt]
  rfl

theorem paidCodeDecodes (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 : Bool) :
    replayDeliveries.map (ePair (env18 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9)) =
    [(x1, y1), (x2, y2), (x3, y3), (x4, y4), (x5, y5), (x6, y6), (x7, y7), (x8, y8), (x9, y9)] := by
  rw [replayIsExact]
  exact exactDecode x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9

end Code21Locality
#print axioms Code21Locality.locality
#print axioms Code21Locality.replayIsExact
#print axioms Code21Locality.paidCodeDecodes

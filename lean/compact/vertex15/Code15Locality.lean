import Code15Kernel
namespace Code15Locality
open Code15Kernel

/-! The F4 code on the 15-site opening. Site v reads a from v-1, b from v-6 and
c from v-4 (a wrapping arc is a native input). Sites 0-4, 5-9 and 10-14 carry
the parameters 0, 1 and z; the slope through a and b at the parameters of v-1
and v-6 extends a to v+4, and the same slope extends c to v+1 and v+6.
Coefficient 1 is the identity, 2 is multiplication by z and 3 by z + 1. -/

def hs : List Nat := List.range 15
def edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (10, 14), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14)]
def demands : List (Nat × Nat) := [(0, 14), (0, 11), (1, 12), (2, 13), (3, 14), (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14)]

-- Slots 0--10 are demand outputs and also name their native inputs.
-- Slots 11--44 each identify one physical wire, oriented upward.
structure Op where
  slot : Nat
  site : Nat
  terms : List (Nat × Nat)

def p0 : Op := ⟨11, 0, [(3, 0), (3, 5), (1, 1)]⟩
def p1 : Op := ⟨36, 0, [(1, 0), (1, 5), (1, 1)]⟩
def p2 : Op := ⟨25, 0, [(2, 0), (3, 5)]⟩
def p3 : Op := ⟨12, 1, [(1, 11), (1, 6), (1, 2)]⟩
def p4 : Op := ⟨37, 1, [(2, 11), (2, 6), (1, 2)]⟩
def p5 : Op := ⟨26, 1, [(2, 11), (3, 6)]⟩
def p6 : Op := ⟨13, 2, [(1, 12), (1, 7), (1, 3)]⟩
def p7 : Op := ⟨38, 2, [(2, 12), (2, 7), (1, 3)]⟩
def p8 : Op := ⟨27, 2, [(2, 12), (3, 7)]⟩
def p9 : Op := ⟨14, 3, [(1, 13), (1, 8), (1, 4)]⟩
def p10 : Op := ⟨39, 3, [(2, 13), (2, 8), (1, 4)]⟩
def p11 : Op := ⟨28, 3, [(2, 13), (3, 8)]⟩
def p12 : Op := ⟨15, 4, [(3, 14), (3, 9), (1, 25)]⟩
def p13 : Op := ⟨40, 4, [(1, 14), (1, 9), (1, 25)]⟩
def p14 : Op := ⟨29, 4, [(2, 14), (3, 9)]⟩
def p15 : Op := ⟨16, 5, [(3, 15), (3, 10), (1, 26)]⟩
def p16 : Op := ⟨41, 5, [(1, 15), (1, 10), (1, 26)]⟩
def p17 : Op := ⟨30, 5, [(2, 15), (3, 10)]⟩
def p18 : Op := ⟨17, 6, [(1, 16), (1, 36), (1, 27)]⟩
def p19 : Op := ⟨42, 6, [(2, 16), (2, 36), (1, 27)]⟩
def p20 : Op := ⟨31, 6, [(2, 16), (3, 36)]⟩
def p21 : Op := ⟨18, 7, [(1, 17), (1, 37), (1, 28)]⟩
def p22 : Op := ⟨43, 7, [(2, 17), (2, 37), (1, 28)]⟩
def p23 : Op := ⟨32, 7, [(2, 17), (3, 37)]⟩
def p24 : Op := ⟨19, 8, [(1, 18), (1, 38), (1, 29)]⟩
def p25 : Op := ⟨44, 8, [(2, 18), (2, 38), (1, 29)]⟩
def p26 : Op := ⟨33, 8, [(2, 18), (3, 38)]⟩
def p27 : Op := ⟨20, 9, [(3, 19), (3, 39), (1, 30)]⟩
def p28 : Op := ⟨5, 9, [(1, 19), (1, 39), (1, 30)]⟩
def p29 : Op := ⟨34, 9, [(2, 19), (3, 39)]⟩
def p30 : Op := ⟨21, 10, [(3, 20), (3, 40), (1, 31)]⟩
def p31 : Op := ⟨6, 10, [(1, 20), (1, 40), (1, 31)]⟩
def p32 : Op := ⟨35, 10, [(2, 20), (3, 40)]⟩
def p33 : Op := ⟨22, 11, [(1, 21), (1, 41), (1, 32)]⟩
def p34 : Op := ⟨7, 11, [(2, 21), (2, 41), (1, 32)]⟩
def p35 : Op := ⟨1, 11, [(2, 21), (3, 41)]⟩
def p36 : Op := ⟨23, 12, [(1, 22), (1, 42), (1, 33)]⟩
def p37 : Op := ⟨8, 12, [(2, 22), (2, 42), (1, 33)]⟩
def p38 : Op := ⟨2, 12, [(2, 22), (3, 42)]⟩
def p39 : Op := ⟨24, 13, [(1, 23), (1, 43), (1, 34)]⟩
def p40 : Op := ⟨9, 13, [(2, 23), (2, 43), (1, 34)]⟩
def p41 : Op := ⟨3, 13, [(2, 23), (3, 43)]⟩
def p42 : Op := ⟨0, 14, [(3, 24), (3, 44), (1, 35)]⟩
def p43 : Op := ⟨10, 14, [(1, 24), (1, 44), (1, 35)]⟩
def p44 : Op := ⟨4, 14, [(2, 24), (3, 44)]⟩
def ops : List Op := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44]

def inValid (v : Nat) (term : Nat × Nat) : Bool :=
  let (coef, k) := term
  (coef == 1 || coef == 2 || coef == 3) &&
  if k < 11 then
    (demands[k]?.map Prod.fst) == some v
  else
    match edges[k-11]? with
    | none => false
    | some (s,t) => t == v && decide ((hs[s]?.getD 99) < (hs[v]?.getD 0))

def outValid (op : Op) : Bool :=
  if op.slot < 11 then (demands[op.slot]?.map Prod.snd) == some op.site else
    (edges[op.slot-11]?.map Prod.fst) == some op.site

def ready : List Nat → List Op → Bool
  | _, [] => true
  | earlier, op :: rest =>
    op.terms.all (fun t => if t.2 < 11 then true else earlier.contains t.2) &&
    ready (op.slot :: earlier) rest

/-- Every operation runs at one site, reads only that site's native inputs and
wires arriving at it from lower sites, and writes one wire leaving the site or
one delivery at the site; every slot is written once, after its inputs. -/
def valid : Bool :=
  demands.length == 11 && edges.length == 34 &&
  ops.length == 45 &&
  (List.range 45).all (fun s => (ops.filter (fun op => op.slot == s)).length == 1) &&
  ops.all (fun op => outValid op && !(op.terms.isEmpty) && op.terms.all (inValid op.site)) &&
  ready [] ops &&
  edges.all (fun (s,t) => decide (s < 15) && decide (t < 15) &&
    decide ((hs[s]?.getD 99) < (hs[t]?.getD 0)) &&
    (edges.filter (fun (a,b) => (s == a && t == b) || (s == b && t == a))).length == 1)

theorem locality : valid = true := by rfl

def evalZero : F4E := (.sum (.var 0) (.var 0), .sum (.var 0) (.var 0))

def readOut (k : Nat) : List (Nat × F4E) → F4E
  | [] => evalZero
  | (id, e) :: rest => if k = id then e else readOut k rest

def termValue (st : List (Nat × F4E)) (t : Nat × Nat) : F4E :=
  let a := if t.2 < 11 then mkIn t.2 else readOut t.2 st
  if t.1 = 2 then m2 a else if t.1 = 3 then m3 a else a

def operationValue (st : List (Nat × F4E)) : List (Nat × Nat) → F4E
  | [] => evalZero
  | t :: ts => ts.foldl (fun acc q => a4 acc (termValue st q)) (termValue st t)

def runOp (st : List (Nat × F4E)) (op : Op) : List (Nat × F4E) :=
  (op.slot, operationValue st op.terms) :: st
def snap0 : List (Nat × F4E) := []
def r11 : F4E := a4 (a4 (m3 (mkIn 0)) (m3 (mkIn 5))) (mkIn 1)
def snap1 : List (Nat × F4E) := (11, r11) :: snap0
private theorem step0 : runOp snap0 p0 = snap1 := by rfl
def r36 : F4E := a4 (a4 (mkIn 0) (mkIn 5)) (mkIn 1)
def snap2 : List (Nat × F4E) := (36, r36) :: snap1
private theorem step1 : runOp snap1 p1 = snap2 := by rfl
def r25 : F4E := a4 (m2 (mkIn 0)) (m3 (mkIn 5))
def snap3 : List (Nat × F4E) := (25, r25) :: snap2
private theorem step2 : runOp snap2 p2 = snap3 := by rfl
def r12 : F4E := a4 (a4 r11 (mkIn 6)) (mkIn 2)
def snap4 : List (Nat × F4E) := (12, r12) :: snap3
private theorem step3 : runOp snap3 p3 = snap4 := by rfl
def r37 : F4E := a4 (a4 (m2 r11) (m2 (mkIn 6))) (mkIn 2)
def snap5 : List (Nat × F4E) := (37, r37) :: snap4
private theorem step4 : runOp snap4 p4 = snap5 := by rfl
def r26 : F4E := a4 (m2 r11) (m3 (mkIn 6))
def snap6 : List (Nat × F4E) := (26, r26) :: snap5
private theorem step5 : runOp snap5 p5 = snap6 := by rfl
def r13 : F4E := a4 (a4 r12 (mkIn 7)) (mkIn 3)
def snap7 : List (Nat × F4E) := (13, r13) :: snap6
private theorem step6 : runOp snap6 p6 = snap7 := by rfl
def r38 : F4E := a4 (a4 (m2 r12) (m2 (mkIn 7))) (mkIn 3)
def snap8 : List (Nat × F4E) := (38, r38) :: snap7
private theorem step7 : runOp snap7 p7 = snap8 := by rfl
def r27 : F4E := a4 (m2 r12) (m3 (mkIn 7))
def snap9 : List (Nat × F4E) := (27, r27) :: snap8
private theorem step8 : runOp snap8 p8 = snap9 := by rfl
def r14 : F4E := a4 (a4 r13 (mkIn 8)) (mkIn 4)
def snap10 : List (Nat × F4E) := (14, r14) :: snap9
private theorem step9 : runOp snap9 p9 = snap10 := by rfl
def r39 : F4E := a4 (a4 (m2 r13) (m2 (mkIn 8))) (mkIn 4)
def snap11 : List (Nat × F4E) := (39, r39) :: snap10
private theorem step10 : runOp snap10 p10 = snap11 := by rfl
def r28 : F4E := a4 (m2 r13) (m3 (mkIn 8))
def snap12 : List (Nat × F4E) := (28, r28) :: snap11
private theorem step11 : runOp snap11 p11 = snap12 := by rfl
def r15 : F4E := a4 (a4 (m3 r14) (m3 (mkIn 9))) r25
def snap13 : List (Nat × F4E) := (15, r15) :: snap12
private theorem step12 : runOp snap12 p12 = snap13 := by rfl
def r40 : F4E := a4 (a4 r14 (mkIn 9)) r25
def snap14 : List (Nat × F4E) := (40, r40) :: snap13
private theorem step13 : runOp snap13 p13 = snap14 := by rfl
def r29 : F4E := a4 (m2 r14) (m3 (mkIn 9))
def snap15 : List (Nat × F4E) := (29, r29) :: snap14
private theorem step14 : runOp snap14 p14 = snap15 := by rfl
def r16 : F4E := a4 (a4 (m3 r15) (m3 (mkIn 10))) r26
def snap16 : List (Nat × F4E) := (16, r16) :: snap15
private theorem step15 : runOp snap15 p15 = snap16 := by rfl
def r41 : F4E := a4 (a4 r15 (mkIn 10)) r26
def snap17 : List (Nat × F4E) := (41, r41) :: snap16
private theorem step16 : runOp snap16 p16 = snap17 := by rfl
def r30 : F4E := a4 (m2 r15) (m3 (mkIn 10))
def snap18 : List (Nat × F4E) := (30, r30) :: snap17
private theorem step17 : runOp snap17 p17 = snap18 := by rfl
def r17 : F4E := a4 (a4 r16 r36) r27
def snap19 : List (Nat × F4E) := (17, r17) :: snap18
private theorem step18 : runOp snap18 p18 = snap19 := by rfl
def r42 : F4E := a4 (a4 (m2 r16) (m2 r36)) r27
def snap20 : List (Nat × F4E) := (42, r42) :: snap19
private theorem step19 : runOp snap19 p19 = snap20 := by rfl
def r31 : F4E := a4 (m2 r16) (m3 r36)
def snap21 : List (Nat × F4E) := (31, r31) :: snap20
private theorem step20 : runOp snap20 p20 = snap21 := by rfl
def r18 : F4E := a4 (a4 r17 r37) r28
def snap22 : List (Nat × F4E) := (18, r18) :: snap21
private theorem step21 : runOp snap21 p21 = snap22 := by rfl
def r43 : F4E := a4 (a4 (m2 r17) (m2 r37)) r28
def snap23 : List (Nat × F4E) := (43, r43) :: snap22
private theorem step22 : runOp snap22 p22 = snap23 := by rfl
def r32 : F4E := a4 (m2 r17) (m3 r37)
def snap24 : List (Nat × F4E) := (32, r32) :: snap23
private theorem step23 : runOp snap23 p23 = snap24 := by rfl
def r19 : F4E := a4 (a4 r18 r38) r29
def snap25 : List (Nat × F4E) := (19, r19) :: snap24
private theorem step24 : runOp snap24 p24 = snap25 := by rfl
def r44 : F4E := a4 (a4 (m2 r18) (m2 r38)) r29
def snap26 : List (Nat × F4E) := (44, r44) :: snap25
private theorem step25 : runOp snap25 p25 = snap26 := by rfl
def r33 : F4E := a4 (m2 r18) (m3 r38)
def snap27 : List (Nat × F4E) := (33, r33) :: snap26
private theorem step26 : runOp snap26 p26 = snap27 := by rfl
def r20 : F4E := a4 (a4 (m3 r19) (m3 r39)) r30
def snap28 : List (Nat × F4E) := (20, r20) :: snap27
private theorem step27 : runOp snap27 p27 = snap28 := by rfl
def r5 : F4E := a4 (a4 r19 r39) r30
def snap29 : List (Nat × F4E) := (5, r5) :: snap28
private theorem step28 : runOp snap28 p28 = snap29 := by rfl
def r34 : F4E := a4 (m2 r19) (m3 r39)
def snap30 : List (Nat × F4E) := (34, r34) :: snap29
private theorem step29 : runOp snap29 p29 = snap30 := by rfl
def r21 : F4E := a4 (a4 (m3 r20) (m3 r40)) r31
def snap31 : List (Nat × F4E) := (21, r21) :: snap30
private theorem step30 : runOp snap30 p30 = snap31 := by rfl
def r6 : F4E := a4 (a4 r20 r40) r31
def snap32 : List (Nat × F4E) := (6, r6) :: snap31
private theorem step31 : runOp snap31 p31 = snap32 := by rfl
def r35 : F4E := a4 (m2 r20) (m3 r40)
def snap33 : List (Nat × F4E) := (35, r35) :: snap32
private theorem step32 : runOp snap32 p32 = snap33 := by rfl
def r22 : F4E := a4 (a4 r21 r41) r32
def snap34 : List (Nat × F4E) := (22, r22) :: snap33
private theorem step33 : runOp snap33 p33 = snap34 := by rfl
def r7 : F4E := a4 (a4 (m2 r21) (m2 r41)) r32
def snap35 : List (Nat × F4E) := (7, r7) :: snap34
private theorem step34 : runOp snap34 p34 = snap35 := by rfl
def r1 : F4E := a4 (m2 r21) (m3 r41)
def snap36 : List (Nat × F4E) := (1, r1) :: snap35
private theorem step35 : runOp snap35 p35 = snap36 := by rfl
def r23 : F4E := a4 (a4 r22 r42) r33
def snap37 : List (Nat × F4E) := (23, r23) :: snap36
private theorem step36 : runOp snap36 p36 = snap37 := by rfl
def r8 : F4E := a4 (a4 (m2 r22) (m2 r42)) r33
def snap38 : List (Nat × F4E) := (8, r8) :: snap37
private theorem step37 : runOp snap37 p37 = snap38 := by rfl
def r2 : F4E := a4 (m2 r22) (m3 r42)
def snap39 : List (Nat × F4E) := (2, r2) :: snap38
private theorem step38 : runOp snap38 p38 = snap39 := by rfl
def r24 : F4E := a4 (a4 r23 r43) r34
def snap40 : List (Nat × F4E) := (24, r24) :: snap39
private theorem step39 : runOp snap39 p39 = snap40 := by rfl
def r9 : F4E := a4 (a4 (m2 r23) (m2 r43)) r34
def snap41 : List (Nat × F4E) := (9, r9) :: snap40
private theorem step40 : runOp snap40 p40 = snap41 := by rfl
def r3 : F4E := a4 (m2 r23) (m3 r43)
def snap42 : List (Nat × F4E) := (3, r3) :: snap41
private theorem step41 : runOp snap41 p41 = snap42 := by rfl
def r0 : F4E := a4 (a4 (m3 r24) (m3 r44)) r35
def snap43 : List (Nat × F4E) := (0, r0) :: snap42
private theorem step42 : runOp snap42 p42 = snap43 := by rfl
def r10 : F4E := a4 (a4 r24 r44) r35
def snap44 : List (Nat × F4E) := (10, r10) :: snap43
private theorem step43 : runOp snap43 p43 = snap44 := by rfl
def r4 : F4E := a4 (m2 r24) (m3 r44)
def snap45 : List (Nat × F4E) := (4, r4) :: snap44
private theorem step44 : runOp snap44 p44 = snap45 := by rfl
def replay : List (Nat × F4E) := ops.foldl runOp snap0
private theorem replayAt : replay = snap45 := by
  unfold replay ops
  simp only [List.foldl_cons, step0, step1, step2, step3, step4, step5, step6, step7, step8, step9, step10, step11, step12, step13, step14, step15, step16, step17, step18, step19, step20, step21, step22, step23, step24, step25, step26, step27, step28, step29, step30, step31, step32, step33, step34, step35, step36, step37, step38, step39, step40, step41, step42, step43, step44, List.foldl_nil]

def replayDeliveries : List F4E := (List.range 11).map (fun k => readOut k replay)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Each delivery, as an XOR expression in the 22 message bits, is exactly the
two bits of its own message. -/
theorem replayNormal : replayDeliveries.map nPair = [([0], [1]), ([2], [3]), ([4], [5]), ([6], [7]), ([8], [9]), ([10], [11]), ([12], [13]), ([14], [15]), ([16], [17]), ([18], [19]), ([20], [21])] := by
  unfold replayDeliveries
  rw [replayAt]
  rfl

def deliver (env : Nat → Bool) : List (Bool × Bool) := replayDeliveries.map (ePair env)

theorem exactDecode (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 x10 y10 : Bool) :
    deliver (env22 x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 x9 y9 x10 y10) = [(x0, y0), (x1, y1), (x2, y2), (x3, y3), (x4, y4), (x5, y5), (x6, y6), (x7, y7), (x8, y8), (x9, y9), (x10, y10)] := by
  unfold deliver
  rw [sound_all, replayNormal] <;> simp [eNPair, evList, env22, xb_zero_r]

end Code15Locality
#print axioms Code15Locality.locality
#print axioms Code15Locality.replayNormal
#print axioms Code15Locality.exactDecode

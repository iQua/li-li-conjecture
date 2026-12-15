import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FivePortBinary
inductive V : Nat → Type
| nil : V 0
| cons {n} (b : Bool) (bs : V n) : V (n+1)
deriving DecidableEq

def vxor : {n : Nat} → V n → V n → V n
| 0, .nil, .nil => .nil
| _+1, .cons a as, .cons b bs => .cons (a ^^ b) (vxor as bs)

def zero : (n : Nat) → V n
| 0 => .nil
| n+1 => .cons false (zero n)

def basis : (n : Nat) → Nat → V n
| 0, _ => .nil
| n+1, 0 => .cons true (zero n)
| n+1, i+1 => .cons false (basis n i)

def dot : {n : Nat} → V n → V n → Bool
| 0, .nil, .nil => false
| _+1, .cons a as, .cons b bs => (a && b) ^^ dot as bs

theorem bool_step (a b c p q : Bool) :
 (((a ^^ b) && c) ^^ (p ^^ q)) = (((a && c) ^^ p) ^^ ((b && c) ^^ q)) := by
 cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> decide

theorem dot_xor {n} (a b v : V n) :
 dot (vxor a b) v = (dot a v ^^ dot b v) := by
 induction a with
 | nil => cases b; cases v; rfl
 | cons x xs ih =>
   cases b with
   | cons y ys =>
     cases v with
     | cons t ts =>
       simp only [vxor, dot, ih]
       exact bool_step x y t (dot xs ts) (dot ys ts)

abbrev S (A : Type) := A × A

def add {A : Type} (x : A → A → A) (a b : S A) : S A :=
 (x a.1 b.1, x a.2 b.2)

def s2 {A : Type} (x : A → A → A) (a : S A) : S A := (a.2, x a.1 a.2)
def s3 {A : Type} (x : A → A → A) (a : S A) : S A := (x a.1 a.2, a.1)

structure Msg (A : Type) where
 a : S A
 b : S A
 c : S A
 d : S A
 e : S A
 f : S A
 g : S A
 cp : S A
 dp : S A
deriving DecidableEq


structure Ins where
 reg : Nat
 atGate : Nat
 terms : List (Nat × Nat)

def ops : List Ins := [
  ⟨9, 0, [(1,0), (1,1), (1,2)]⟩,
  ⟨10, 0, [(1,0), (1,1), (2,2)]⟩,
  ⟨11, 0, [(1,0), (2,1)]⟩,
  ⟨12, 2, [(1,9), (1,3)]⟩,
  ⟨13, 2, [(1,9), (2,3)]⟩,
  ⟨14, 3, [(1,12), (2,4)]⟩,
  ⟨15, 3, [(1,12), (1,4)]⟩,
  ⟨16, 4, [(3,10), (1,14)]⟩,
  ⟨17, 4, [(1,10), (1,14)]⟩,
  ⟨18, 5, [(2,17), (1,13)]⟩,
  ⟨19, 5, [(3,17), (1,13)]⟩,
  ⟨20, 6, [(3,15), (3,19)]⟩,
  ⟨21, 6, [(2,15), (3,19)]⟩,
  ⟨22, 7, [(1,16), (3,5)]⟩,
  ⟨23, 7, [(1,16), (1,5)]⟩,
  ⟨24, 8, [(1,22), (3,6)]⟩,
  ⟨25, 8, [(1,22), (2,6)]⟩,
  ⟨26, 9, [(2,21), (2,24)]⟩,
  ⟨27, 9, [(2,21), (1,24)]⟩,
  ⟨28, 10, [(1,27), (3,23)]⟩,
  ⟨29, 10, [(3,27), (1,23)]⟩,
  ⟨30, 11, [(3,29), (3,25)]⟩,
  ⟨31, 11, [(2,29), (1,25)]⟩,
  ⟨32, 13, [(3,28), (2,11)]⟩,
  ⟨33, 13, [(2,28), (2,11)]⟩,
  ⟨34, 13, [(3,32)]⟩,
  ⟨35, 14, [(1,34), (1,18)]⟩,
  ⟨36, 14, [(1,34), (3,18)]⟩,
  ⟨37, 12, [(2,8), (3,26)]⟩,
  ⟨38, 12, [(1,8), (3,26)]⟩,
  ⟨39, 15, [(3,35), (1,37)]⟩,
  ⟨40, 15, [(1,35), (3,37)]⟩,
  ⟨41, 16, [(1,31), (3,39)]⟩,
  ⟨42, 16, [(3,31), (3,39)]⟩,
  ⟨43, 17, [(3,42), (2,38)]⟩,
  ⟨44, 17, [(1,42), (1,38)]⟩,
  ⟨45, 18, [(2,43), (3,40)]⟩,
  ⟨46, 18, [(2,43), (2,40)]⟩,
  ⟨47, 19, [(1,7), (1,41)]⟩,
  ⟨48, 19, [(2,7), (1,41)]⟩,
  ⟨49, 20, [(1,33), (1,48)]⟩,
  ⟨50, 20, [(2,33), (3,48)]⟩,
  ⟨51, 21, [(2,45), (2,49)]⟩,
  ⟨52, 21, [(2,45), (3,49)]⟩,
  ⟨53, 22, [(3,52), (2,47)]⟩,
  ⟨54, 22, [(3,52), (3,47)]⟩,
  ⟨55, 23, [(2,53), (3,50)]⟩,
  ⟨56, 23, [(3,53), (3,50)]⟩,
  ⟨57, 25, [(3,55), (1,51), (3,36)]⟩,
  ⟨58, 25, [(1,55), (2,51), (3,36)]⟩,
  ⟨59, 25, [(3,55), (3,51)]⟩,
  ⟨60, 18, [(3,46)]⟩]

/-- Wire metadata: source, destination, register. Vertices 0 and 25 mean u and v. -/
def wires : List (Nat × Nat × Nat) := [
  (0,2,9),
  (2,3,12),
  (0,4,10),
  (3,4,14),
  (4,5,17),
  (2,5,13),
  (3,6,15),
  (5,6,19),
  (4,7,16),
  (7,8,22),
  (6,9,21),
  (8,9,24),
  (9,10,27),
  (7,10,23),
  (10,11,29),
  (8,11,25),
  (10,13,28),
  (0,13,11),
  (5,14,18),
  (9,12,26),
  (11,16,31),
  (13,14,34),
  (13,20,33),
  (14,15,35),
  (12,15,37),
  (15,16,39),
  (16,17,42),
  (12,17,38),
  (17,18,43),
  (15,18,40),
  (16,19,41),
  (19,20,48),
  (18,21,45),
  (20,21,49),
  (21,22,52),
  (19,22,47),
  (22,23,53),
  (20,23,50),
  (23,25,55),
  (21,25,51),
  (14,25,36)]

def scale {A} (x : A → A → A) (c : Nat) (p : S A) : S A :=
 if c = 2 then s2 x p else if c = 3 then s3 x p else p

def lin {A} (x : A → A → A) (z : S A) (f : Nat → S A) : List (Nat × Nat) → S A
| [] => z
| (c,i)::ts => add x (scale x c (f i)) (lin x z f ts)

def applyIns {A} (x : A → A → A) (z : S A) (f : Nat → S A) (op : Ins) (j : Nat) : S A :=
 if j = op.reg then lin x z f op.terms else f j

def exec {A} (x : A → A → A) (z : S A) : List Ins → (Nat → S A) → (Nat → S A)
| [], f => f
| op::os, f => exec x z os (applyIns x z f op)

def inputs {A} (z : S A) (m : Msg A) : Nat → S A
| 0 => m.a | 1 => m.b | 2 => m.c | 3 => m.d | 4 => m.e | 5 => m.f | 6 => m.g
| 7 => m.cp | 8 => m.dp | _ => z

def states {A} (x : A → A → A) (m : Msg A) : Nat → S A :=
 let z := (x m.a.1 m.a.1, x m.a.1 m.a.1)
 exec x z ops (inputs z m)

def outputs {A} (f : Nat → S A) : Msg A := ⟨f 44,f 58,f 20,f 30,f 54,f 60,f 57,f 59,f 56⟩
def run {A} (x : A → A → A) (m : Msg A) : Msg A := outputs (states x m)
def runTrace {A} (x : A → A → A) (m : Msg A) : Msg A × List (Nat × Nat × S A) :=
 let st := states x m
 (outputs st, wires.map (fun (s,t,r) => (s,t,st r)))

def sym : Msg (V 18) := ⟨(basis 18 0, basis 18 1), (basis 18 2, basis 18 3),
 (basis 18 4, basis 18 5), (basis 18 6, basis 18 7),
 (basis 18 8, basis 18 9), (basis 18 10, basis 18 11),
 (basis 18 12, basis 18 13), (basis 18 14, basis 18 15),
 (basis 18 16, basis 18 17)⟩

def fromMask : (n : Nat) → Nat → V n
| 0, _ => .nil
| n+1, m => .cons (m % 2 == 1) (fromMask n (m / 2))
def masks : List (Nat × Nat) := [(1, 2), (4, 8), (16, 32), (64, 128), (256, 512), (1024, 2048), (4096, 8192), (16384, 32768), (65536, 131072), (21, 42), (37, 58), (9, 14), (85, 170), (149, 234), (597, 938), (341, 682), (586, 911), (624, 912), (773, 266), (373, 666), (16, 32), (325, 650), (3658, 1935), (1610, 2959), (15946, 6031), (11850, 14223), (5381, 10762), (15552, 5184), (12549, 4618), (11978, 14159), (64, 128), (6405, 11786), (8961, 12546), (4612, 8968), (4611, 8961), (4358, 8715), (4108, 8196), (147215, 201989), (81679, 136453), (134146, 197635), (80652, 138500), (69892, 139784), (81678, 136455), (81676, 136452), (1, 2), (78604, 135428), (2048, 3072), (86276, 172552), (102660, 188936), (99072, 180480), (217092, 106504), (53252, 24584), (86788, 172296), (86020, 172040), (256, 512), (20484, 40968), (65536, 131072), (4096, 8192), (4, 8), (16384, 32768), (1024, 2048)]
def cert (i : Nat) : S (V 18) :=
  let (a,b) := masks[i]?.getD (0,0)
  (fromMask 18 a, fromMask 18 b)

theorem lin_congr_known (z : S (V 18)) (f : Nat → S (V 18)) (ts : List (Nat × Nat))
    (h : ∀ t ∈ ts, f t.2 = cert t.2) :
    lin vxor z f ts = lin vxor z cert ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | mk c j =>
      simp only [lin]
      rw [h (c,j) (by simp), ih (fun i hi => h i (by simp [hi]))]

def checkCert (z : S (V 18)) (ks : List Nat) : List Ins → Bool
  | [] => [44,58,20,30,54,60,57,59,56].all ks.contains
  | op :: os =>
    op.terms.all (fun t => ks.contains t.2) &&
      decide (lin vxor z cert op.terms = cert op.reg) &&
      checkCert z (op.reg :: ks) os

theorem cert_sound (z : S (V 18)) (os : List Ins) (ks : List Nat) (f : Nat → S (V 18))
    (h : checkCert z ks os = true) (he : ∀ i ∈ ks, f i = cert i) :
    outputs (exec vxor z os f) = outputs cert := by
  induction os generalizing ks f with
  | nil =>
    simp only [checkCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.contains_iff_mem] at h
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
    simp only [exec, outputs]
    rw [he 44 h0, he 58 h1, he 20 h2, he 30 h3, he 54 h4,
      he 60 h5, he 57 h6, he 59 h7, he 56 h8]
  | cons op os ih =>
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨haveTerms,eqReg⟩,hRest⟩
    apply ih (op.reg :: ks) (applyIns vxor z f op) hRest
    intro i hi
    by_cases hReg : i = op.reg
    · subst i
      simp only [applyIns, if_pos rfl]
      rw [lin_congr_known z f op.terms (fun t ht =>
        he t.2 (List.contains_iff_mem.mp (List.all_eq_true.mp haveTerms t ht)))]
      exact eqReg
    · simp only [applyIns, if_neg hReg]
      exact he i ((List.mem_cons.mp hi).resolve_left hReg)

theorem basisDecode : run vxor sym = sym := by
  let z : S (V 18) := (zero 18, zero 18)
  let ks := List.range 9
  change outputs (exec vxor z ops (inputs z sym)) = sym
  have hv : checkCert z ks ops = true := by decide
  have hs : (ks.all fun i => decide (inputs z sym i = cert i)) = true := by decide
  have he : ∀ i ∈ ks, inputs z sym i = cert i := fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp hs i hi)
  rw [cert_sound z ops ks (inputs z sym) hv he]
  rfl

def evalS {n} (v : V n) (s : S (V n)) : S Bool := (dot s.1 v, dot s.2 v)
def evalMsg {n} (v : V n) (m : Msg (V n)) : Msg Bool :=
 ⟨evalS v m.a,evalS v m.b,evalS v m.c,evalS v m.d,evalS v m.e,
   evalS v m.f,evalS v m.g,evalS v m.cp,evalS v m.dp⟩

theorem eval_add {n} (v : V n) (a b : S (V n)) :
 evalS v (add vxor a b) = add Bool.xor (evalS v a) (evalS v b) := by
 simp [evalS, add, dot_xor]
theorem eval_scale {n} (v : V n) (c : Nat) (a : S (V n)) :
 evalS v (scale vxor c a) = scale Bool.xor c (evalS v a) := by
 unfold scale
 by_cases hc : c = 2 <;> by_cases hd : c = 3 <;> simp [hc, hd, s2, s3, evalS, dot_xor]
theorem eval_lin {n} (v : V n) (z : S (V n)) (f : Nat → S (V n)) (ts) :
 evalS v (lin vxor z f ts) = lin Bool.xor (evalS v z) (fun i => evalS v (f i)) ts := by
 induction ts with
 | nil => rfl
 | cons h ts ih =>
   cases h
   simp only [lin, eval_add, eval_scale, ih]

theorem eval_exec {n} (v : V n) (z : S (V n)) (f : Nat → S (V n)) (os) :
 (fun i => evalS v (exec vxor z os f i)) =
 exec Bool.xor (evalS v z) os (fun i => evalS v (f i)) := by
 induction os generalizing f with
 | nil => rfl
 | cons h os ih =>
   simp only [exec]
   rw [ih]
   apply congrArg (exec Bool.xor (evalS v z) os)
   funext i
   by_cases he : i = h.reg
   · simpa only [applyIns, if_pos he] using eval_lin v z f h.terms
   · simp only [applyIns, if_neg he]

theorem eval_inputs {n} (v : V n) (z : S (V n)) (m : Msg (V n)) :
 (fun i => evalS v (inputs z m i)) = inputs (evalS v z) (evalMsg v m) := by
 funext i
 rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl

theorem eval_states {n} (v : V n) (m : Msg (V n)) :
 (fun i => evalS v (states vxor m i)) = states Bool.xor (evalMsg v m) := by
 simp only [states]
 rw [eval_exec, eval_inputs]
 simp [evalS, evalMsg, dot_xor]

theorem run_eval {n} (v : V n) (m : Msg (V n)) :
 evalMsg v (run vxor m) = run Bool.xor (evalMsg v m) := by
 have H := eval_states v m
 change outputs (fun i => evalS v (states vxor m i)) = outputs (states Bool.xor (evalMsg v m))
 rw [H]
def pack (a : S Bool) (b : S Bool) (c : S Bool) (d : S Bool) (e : S Bool) (f : S Bool) (g : S Bool) (cp : S Bool) (dp : S Bool) : V 18 := .cons a.1 (.cons a.2 (.cons b.1 (.cons b.2 (.cons c.1 (.cons c.2 (.cons d.1 (.cons d.2 (.cons e.1 (.cons e.2 (.cons f.1 (.cons f.2 (.cons g.1 (.cons g.2 (.cons cp.1 (.cons cp.2 (.cons dp.1 (.cons dp.2 (.nil))))))))))))))))))
theorem packed_eval (a : S Bool) (b : S Bool) (c : S Bool) (d : S Bool) (e : S Bool) (f : S Bool) (g : S Bool) (cp : S Bool) (dp : S Bool) :
 evalMsg (pack a b c d e f g cp dp) sym = ⟨a,b,c,d,e,f,g,cp,dp⟩ := by
 simp [evalMsg, evalS, pack, sym, basis, zero, dot]

theorem allNineDecode (m : Msg Bool) : run Bool.xor m = m := by
 cases m with
 | mk a b c d e f g cp dp =>
   let v := pack a b c d e f g cp dp
   have h₁ : evalMsg v sym = ⟨a,b,c,d,e,f,g,cp,dp⟩ := packed_eval a b c d e f g cp dp
   have h₂ := run_eval v sym
   rw [basisDecode, h₁] at h₂
   exact h₂.symm
#print axioms basisDecode
#print axioms allNineDecode
end FivePortBinary

namespace FivePortBinary

/-! The physical graph contracts the internal wires 6--9 and 16--19.
    Register indices refer to the code table above. -/
def fuse : Nat → Nat
  | 9 => 6
  | 19 => 16
  | v => v

def vertices : List Nat :=
  [0,2,3,4,5,6,7,8,10,11,13,25,23,22,21,20,16,18,17,15,12,14]

def physicalWires : List (Nat × Nat × Nat) :=
  (wires.map fun (a,b,r) => (fuse a, fuse b, r)).filter
    (fun (a,b,_) => a != b)

def paidArcs : List (Nat × Nat) := physicalWires.map (fun (a,b,_) => (a,b))

def demandPairs : List (Nat × Nat) :=
  [(0,17),(0,25),(0,6),(2,11),(3,22),(7,18),(8,25),(16,25),(12,23)]

def outputRegisters : List Nat := [44,58,20,30,54,60,57,59,56]
def sourceOwners : List (Nat × Nat) :=
  (List.range 9).zip (demandPairs.map Prod.fst)

def registerOwner (owners : List (Nat × Nat)) (r : Nat) : Option Nat :=
  ((owners.find? fun p => p.1 == r)).map Prod.snd

def opsLocal (owners : List (Nat × Nat)) : List Ins → Bool
  | [] =>
    physicalWires.all (fun (a,_,r) => registerOwner owners r == some a) &&
    (outputRegisters.zip (demandPairs.map Prod.snd)).all
      (fun (r,d) => registerOwner owners r == some d)
  | op :: rest =>
    let v := fuse op.atGate
    vertices.contains v &&
    (registerOwner owners op.reg).isNone &&
    op.terms.all (fun (c,r) =>
      1 ≤ c && c ≤ 3 && match registerOwner owners r with
      | none => false
      | some s => s == v || physicalWires.contains (s,v,r)) &&
    opsLocal ((op.reg,v) :: owners) rest

def localityValid : Bool :=
  decide (vertices.length = 22 ∧ vertices.Nodup ∧
    physicalWires.length = 39 ∧ demandPairs.length = 9 ∧
    (paidArcs.map (fun (a,b) => (min a b, max a b))).Nodup) &&
  physicalWires.all (fun (a,b,_) => vertices.contains a && vertices.contains b) &&
  demandPairs.all (fun (s,t) => vertices.contains s && vertices.contains t && s != t) &&
  opsLocal sourceOwners ops

theorem locality : localityValid = true := by decide

#print axioms locality

end FivePortBinary

namespace FivePortBinary

/-- Binary execution and its actual paid transmissions, indexed by arc. The contracted
    registers stay local and therefore do not occur in the returned transmission list. -/
def runPhysical (m : Msg Bool) : Msg Bool × List (Nat × Nat × S Bool) :=
  let st := states Bool.xor m
  (outputs st, physicalWires.map (fun (s,t,r) => (s,t,st r)))

theorem paidTraceDecodes (m : Msg Bool) :
    (runPhysical m).1 = m ∧
    ((runPhysical m).2.map fun (s,t,_) => (s,t)) = paidArcs := by
  refine ⟨allNineDecode m, ?_⟩
  simp only [runPhysical, paidArcs, List.map_map, Function.comp_def]

#print axioms paidTraceDecodes

end FivePortBinary

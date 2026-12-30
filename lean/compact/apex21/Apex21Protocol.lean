import Apex21Code

namespace Apex21

abbrev Message (bits : Nat) := K → Fin bits → Bool
abbrev Schedule (rounds : Nat) := Fin rounds → E → Bool
abbrev Traffic (bits rounds : Nat) := Message bits → Fin rounds → E → Bool

def sender {r : Nat} (d : Schedule r) (t : Fin r) (e : E) : V :=
  if d t e then (edge e).1 else (edge e).2

def receiver {r : Nat} (d : Schedule r) (t : Fin r) (e : E) : V :=
  if d t e then (edge e).2 else (edge e).1

def Own {n : Nat} (v : V) (x y : Message n) : Prop :=
  ∀ k, (dem k).1 = v → x k = y k

/-- A fixed schedule chooses one direction on each undirected edge per round.
    Each use carries one bit. A bit is determined by local sources and strictly
    earlier receipts. The final local view determines each requested message. -/
structure Protocol (bits rounds : Nat) where
  dir : Schedule rounds
  send : Traffic bits rounds
  causal : ∀ x y t e, Own (sender dir t e) x y →
    (∀ s f, s < t → receiver dir s f = sender dir t e → send x s f = send y s f) →
    send x t e = send y t e
  decodes : ∀ x y k, Own (dem k).2 x y →
    (∀ s f, receiver dir s f = (dem k).2 → send x s f = send y s f) →
    x k = y k

namespace Pipeline

variable {B : Nat}

def block (x : Message (2 * B)) (b : Fin B) : Payload :=
  fun k => (x k ⟨2 * b.val, by omega⟩, x k ⟨2 * b.val + 1, by omega⟩)

def tick (b : Fin B) (e : E) (i : Fin 2) : Fin (2 * (B + 16)) :=
  ⟨2 * (b.val + height (edge e).1) + i.val, by
    have := heightBound (edge e).1
    omega⟩

def bit (w : Word) (i : Nat) := if i = 0 then w.1 else w.2

/-- Idle slots carry zero. A pair of consecutive slots conveys one symbol. -/
def send (x : Message (2 * B)) (t : Fin (2 * (B + 16))) (e : E) : Bool :=
  if h : height (edge e).1 ≤ t.val / 2 ∧ t.val / 2 - height (edge e).1 < B then
    bit (symbol (block x ⟨t.val / 2 - height (edge e).1, h.2⟩) e) (t.val % 2)
  else false

theorem sendTick (x : Message (2 * B)) (b : Fin B) (e : E) (i : Fin 2) :
    send x (tick b e i) e = bit (symbol (block x b) e) i.val := by
  unfold send
  have h₀ : height (edge e).1 ≤ (tick b e i).val / 2 := by unfold tick; dsimp; omega
  have h₁ : (tick b e i).val / 2 - height (edge e).1 = b.val := by unfold tick; dsimp; omega
  have h₂ : (tick b e i).val % 2 = i.val := by unfold tick; dsimp; omega
  rw [dif_pos (And.intro h₀ (h₁ ▸ b.isLt : (tick b e i).val / 2 - height (edge e).1 < B)), h₂]
  congr 3
  exact congrArg (block x) (Fin.ext h₁)

theorem pairAt (x : Message (2 * B)) (b : Fin B) (e : E) :
    (send x (tick b e 0) e, send x (tick b e 1) e) = symbol (block x b) e := by
  rw [sendTick, sendTick]
  rfl

theorem ownBlock {v : V} {x y : Message (2 * B)} (b : Fin B) (h : Own v x y) :
    ∀ k, (dem k).1 = v → block x b k = block y b k := by
  intro k hk
  unfold block
  rw [h k hk]

theorem causal (x y : Message (2 * B)) (t : Fin (2 * (B + 16))) (e : E)
    (ho : Own (edge e).1 x y)
    (hp : ∀ s f, s < t → (edge f).2 = (edge e).1 → send x s f = send y s f) :
    send x t e = send y t e := by
  unfold send
  split
  · rename_i ht
    let b : Fin B := ⟨t.val / 2 - height (edge e).1, ht.2⟩
    have hv : SameView (edge e).1 (block x b) (block y b) := by
      refine ⟨ownBlock b ho, ?_⟩
      intro f hf
      have early (i : Fin 2) : tick b f i < t := by
        have hs := heightStrict f
        rw [hf] at hs
        change 2 * (t.val / 2 - height (edge e).1 + height (edge f).1) + i.val < t.val
        omega
      rw [← pairAt, ← pairAt, hp _ f (early 0) hf, hp _ f (early 1) hf]
    exact congrArg (fun w => bit w (t.val % 2)) (wireLocal e _ _ hv)
  · rfl

theorem decodes (x y : Message (2 * B)) (k : K) (ho : Own (dem k).2 x y)
    (hp : ∀ s f, (edge f).2 = (dem k).2 → send x s f = send y s f) :
    x k = y k := by
  have h (b : Fin B) : block x b k = block y b k := by
    apply decodeLocal
    refine ⟨ownBlock b ho, ?_⟩
    intro e he
    rw [← pairAt, ← pairAt, hp _ e he, hp _ e he]
  funext i
  let b : Fin B := ⟨i.val / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
  · have hi' : i = (⟨2 * b.val, by omega⟩ : Fin (2 * B)) := by
      apply Fin.ext
      dsimp [b]
      omega
    rw [hi']
    exact congrArg Prod.fst (h b)
  · have hi' : i = (⟨2 * b.val + 1, by omega⟩ : Fin (2 * B)) := by
      apply Fin.ext
      dsimp [b]
      omega
    rw [hi']
    exact congrArg Prod.snd (h b)

end Pipeline

def pipeline (B : Nat) : Protocol (2 * B) (2 * (B + 16)) where
  dir := fun _ _ => true
  send := Pipeline.send
  causal := Pipeline.causal
  decodes := Pipeline.decodes

theorem finiteCode : Nonempty (Protocol 930 962) := ⟨pipeline 465⟩

theorem finiteRate :
    930 * 481 = 465 * 962 ∧ 465 * 30 = 481 * 29 + 1 := by decide

/-- The code rate eventually exceeds each rational p/q below one. -/
theorem approachesOne (p q : Nat) (h : p < q) :
    ∃ N : Nat, ∀ B ≥ N, Nonempty (Protocol (2 * B) (2 * (B + 16))) ∧
      p * (2 * (B + 16)) < q * (2 * B) := by
  refine ⟨16 * p + 1, ?_⟩
  intro B hB
  refine ⟨⟨pipeline B⟩, ?_⟩
  have hm := Nat.mul_le_mul_right (2 * B) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  rw [Nat.mul_add, Nat.mul_add]
  omega

def messageSum {n : Nat} (x y : Message n) : Message n :=
  fun k i => x k i ^^ y k i

theorem pipelineLinear {B : Nat} (x y : Message (2 * B)) (t : Fin (2 * (B + 16))) (e : E) :
    (pipeline B).send (messageSum x y) t e =
      ((pipeline B).send x t e ^^ (pipeline B).send y t e) := by
  have blockSum (b : Fin B) :
      Pipeline.block (messageSum x y) b = combine (Pipeline.block x b) (Pipeline.block y b) := rfl
  change Pipeline.send (messageSum x y) t e = (Pipeline.send x t e ^^ Pipeline.send y t e)
  unfold Pipeline.send
  split
  · rw [blockSum, symbolLinear]
    unfold Pipeline.bit
    split <;> rfl
  · rfl

end Apex21

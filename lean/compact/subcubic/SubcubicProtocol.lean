import SubcubicCode
import SubcubicSchedule

/-!
Messages are arbitrary streams of bits indexed by session. A transmission
on (v,w) in round sent(v,b,j) carries send(x,b,v,j). All other edge slots
are idle. Sinks apply the same local XOR rule as internal vertices.
-/

namespace Subcubic.Net

abbrev Messages := Nat → Nat → Bool

def frame (g : Net) (x : Messages) (b i : Nat) : Bool :=
  x (i / g.width) (b*g.width + i % g.width)

def send (g : Net) (x : Messages) (b v j : Nat) : Bool :=
  g.bit (g.frame x b) v j

structure BinaryProtocol (g : Net) (blocks bits rounds : Nat) : Prop where
  deadline : ∀ b v w j, (v,w) ∈ g.wires → b < blocks → j < g.width →
    g.sent v b j < rounds
  capacity : ∀ e f b c i j, e ∈ g.wires → f ∈ g.wires →
    key e = key f → i < g.width → j < g.width →
    g.sent e.1 b i = g.sent f.1 c j → e = f ∧ b = c ∧ i = j
  localRule : ∀ b < blocks, ∀ v < g.size, g.isSource v = false → ∀ j < g.width,
    (∀ t ∈ (g.row v j).taps,
      (t.sender,v) ∈ g.wires ∧ t.lane < g.width ∧
      g.sent t.sender b t.lane < rounds ∧
      ∀ w, (v,w) ∈ g.wires → g.sent t.sender b t.lane < g.sent v b j) ∧
    (∀ x, g.send x b v j = xorInputs (g.send x b) (g.row v j).taps)
  source : ∀ x k, k < g.demand.length → ∀ b < blocks, ∀ j < g.width,
    b*g.width+j < bits ∧
    g.send x b (g.endpoints k).1 j = x k (b*g.width+j)
  delivery : ∀ x k, k < g.demand.length → ∀ i < bits,
    ∃ b < blocks, ∃ j < g.width,
      b*g.width+j = i ∧ g.send x b (g.endpoints k).2 j = x k i

theorem protocol {g : Net} (width : g.width = 1 ∨ g.width = 2)
    (localCode : g.LocalCode) (dec : g.Decodes) (timing : g.Schedule) (B : Nat) :
    g.BinaryProtocol B (B*g.width) ((B+60)*g.width) := by
  have unpack (x : Messages) (k b j : Nat) (hj : j < g.width) :
      g.frame x b (k*g.width+j) = x k (b*g.width+j) := by
    unfold frame
    have q : (k*g.width+j) / g.width = k := by
      rcases width with h | h <;> rw [h] <;> omega
    have r : (k*g.width+j) % g.width = j := by
      rcases width with h | h <;> rw [h] <;> omega
    rw [q,r]
  refine ⟨timing.1 B, timing.2.2, ?_, ?_, ?_⟩
  · intro b hb v hv hn j hj
    have rule := localCode v hv hn j hj
    refine ⟨?_, fun x => rule.2.2 (g.frame x b)⟩
    intro t ht
    have tap := rule.1 t ht
    exact ⟨tap.1, tap.2, timing.1 _ _ _ _ _ tap.1 hb tap.2,
      fun _ e => timing.2.1 _ _ _ _ _ _ tap.1 e tap.2 hj⟩
  · intro x k hk b hb j hj
    refine ⟨?_, ((dec k hk j hj).2 (g.frame x b)).1.trans (unpack x k b j hj)⟩
    rcases width with h | h <;> rw [h] <;> omega
  · intro x k hk i hi
    have split : ∃ b < B, ∃ j < g.width, b*g.width+j = i := by
      refine ⟨i / g.width, ?_, i % g.width, ?_, ?_⟩ <;>
        rcases width with h | h <;> rw [h] at hi ⊢ <;> omega
    obtain ⟨b,hb,j,hj,rfl⟩ := split
    exact ⟨b,hb,j,hj,rfl,((dec k hk j hj).2 (g.frame x b)).2.trans (unpack x k b j hj)⟩

end Subcubic.Net

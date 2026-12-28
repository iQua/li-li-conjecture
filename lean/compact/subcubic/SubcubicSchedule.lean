import SubcubicModel

namespace Subcubic.Net

/-- Bit i of block b leaves v in frame b + h(v). A sink at height 61
receives its last bit by the end of frame b + 60. -/
def sent (g : Net) (v b i : Nat) := (b + g.height v) * g.width + i

def key (e : Link) : Link := (min e.1 e.2, max e.1 e.2)

def timeOK (g : Net) : Bool :=
  (g.width == 1 || g.width == 2) &&
  (g.wires.all fun e => g.height e.1 < g.height e.2 && g.height e.2 ≤ 61)

def Schedule (g : Net) : Prop :=
  (∀ B b v w i, (v,w) ∈ g.wires → b < B → i < g.width →
      g.sent v b i < (B+60) * g.width) ∧
  (∀ u v w b i j, (u,v) ∈ g.wires → (v,w) ∈ g.wires →
      i < g.width → j < g.width → g.sent u b i < g.sent v b j) ∧
  (∀ e f b c i j, e ∈ g.wires → f ∈ g.wires →
      key e = key f → i < g.width → j < g.width →
      g.sent e.1 b i = g.sent f.1 c j → e = f ∧ b = c ∧ i = j)

theorem schedule {g : Net} (h : g.timeOK = true) : g.Schedule := by
  simp only [timeOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · intro B b v w i e hb hi
    have hh : g.height v < g.height w ∧ g.height w ≤ 61 := h.2 _ e
    unfold sent
    rcases h.1 with hw | hw <;> rw [hw] <;> omega
  · intro u v w b i j e _ hi hj
    have hh : g.height u < g.height v := (h.2 _ e).1
    unfold sent
    rcases h.1 with hw | hw <;> rw [hw] <;> omega
  · rintro ⟨u,v⟩ ⟨x,y⟩ b c i j he hf hk hi hj ht
    have he' : g.height u < g.height v := (h.2 _ he).1
    have hf' : g.height x < g.height y := (h.2 _ hf).1
    simp only [key, Prod.mk.injEq] at hk
    have alt : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by omega
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨rfl, ?_⟩
      simp only [sent] at ht
      rcases h.1 with hw | hw <;> rw [hw] at ht <;> omega
    · omega

end Subcubic.Net

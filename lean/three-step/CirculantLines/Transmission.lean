import CirculantLines.Wiring

namespace CirculantLines.Line
open Binary
noncomputable section

variable {s B : ℕ}

/-- The assigned coordinate, if any, is unique. All unused rounds are padded
by a zero. The slot selection is independent of the source messages. -/
def tx (x : Input s (Bits B)) (d : Port) (j t : ℕ) : Bool := by
  classical
  exact if h : ∃ a : Bits B, send a.1.val j a.2 = t then
    response x h.choose.1 j h.choose.2 d else false

theorem tx_sent (x : Input s (Bits B)) (d : Port) (j : ℕ) (b : Fin B) (l : Bool) :
    tx x d j (send b.val j l) = response x b j l d := by
  classical
  have h : ∃ a : Bits B, send a.1.val j a.2 = send b.val j l := ⟨(b,l),rfl⟩
  unfold tx
  rw [dite_eq_left h]
  obtain ⟨e,g⟩ := no_collision _ _ _ _ _ h.choose_spec
  rw [Fin.ext e,g]

private theorem bit_input (hs : 1 ≤ s) {x y : Input s (Bits B)} {b : Fin B}
    {j : ℕ} {l : Bool} (hj : j < sites s) (view : SameView tx x y j (send b.val j l))
    (d : Port) (k : Bool) (same : d = .short → k = l) :
    bit k (head (run gate (state x b) j) d) = bit k (head (run gate (state y b) j) d) := by
  by_cases h : j < delay s d
  · rw [source _ _ _ h, source _ _ _ h, state_bit, state_bit]
    exact congrFun (view.1 d ⟨j,h⟩ rfl) (b,k)
  have hl : delay s d ≤ j := by omega
  have he := Nat.sub_add_cancel hl
  have hr : send b.val (j-delay s d) k < send b.val j l := by
    by_cases hd : d = .short
    · rw [same hd,hd]
      subst d
      exact short_ready b.val j l hl
    · exact long_ready b.val j _ l k (by cases d <;> simp [delay] at *; omega) hl
  have eq := view.2 d (j-delay s d) _ (by omega) (Or.inr he.symm) hr
  rw [tx_sent,tx_sent] at eq
  rw [wire _ _ _ hl,wire _ _ _ hl]
  exact eq

private theorem both_bits {x y : Binary.Symbol} (h : ∀ l, bit l x = bit l y) : x = y := by
  have ha : x.a = y.a := h false
  have hb : x.b = y.b := h true
  cases x
  cases y
  congr

private theorem local_output (x : Input s (Bits B)) (b : Fin B) (j : ℕ) (l : Bool) (d : Port) :
    response x b j l d =
      select (emit l (bit l (head (run gate (state x b) j) .short))
        (head (run gate (state x b) j) .high) (head (run gate (state x b) j) .low)) d := by
  rw [causal]
  cases d <;> rfl

/-- One coordinate of the short input suffices. The two long inputs are
available in full, either as local messages or as strictly earlier bits. -/
theorem local_bit (hs : 1 ≤ s) {x y : Input s (Bits B)} {b : Fin B}
    {j : ℕ} {l : Bool} (hj : j < sites s) (view : SameView tx x y j (send b.val j l))
    (d : Port) : response x b j l d = response y b j l d := by
  have hx := bit_input hs hj view .short l (fun _ => rfl)
  have hy := both_bits (fun k => bit_input hs hj view .high k (by simp))
  have hz := both_bits (fun k => bit_input hs hj view .low k (by simp))
  rw [local_output,local_output,hx,hy,hz]

/-- A complete binary protocol in the same model as the singleton cut. -/
def interleaved (hs : 1 ≤ s) (B : ℕ) : Protocol s (Bits B) (2*B+sites s-2) where
  forward := fun _ _ _ => true
  signal := tx
  send_local := by
    intro x y d j t he _ view
    have hj : j < sites s := by omega
    by_cases ht : ∃ a : Bits B, send a.1.val j a.2 = t
    · obtain ⟨⟨b,l⟩,rfl⟩ := ht
      rw [tx_sent,tx_sent]
      exact local_bit hs hj view d
    · simp only [tx,dite_eq_right ht]
  recover := by
    intro x y d i view
    funext a
    obtain ⟨b,l⟩ := a
    have hj := (sink_bounds s d i).2.1
    have ht := last_decode b.val B _ _ l b.isLt hj
    have hv : SameView tx x y (sink s d i) (send b.val (sink s d i) l) :=
      ⟨view.1,fun e k r hk hv hr => view.2 e k r hk hv (hr.trans_le ht)⟩
    rw [← response_at_sink x b l d i,← response_at_sink y b l d i]
    exact local_bit hs hj hv d

end
end CirculantLines.Line

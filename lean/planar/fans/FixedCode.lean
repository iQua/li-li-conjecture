import Distance

/-!
Fixed schedules on undirected networks. Each edge slot carries a single
symbol in one direction per round. A local function is specified by
invariance under changes outside its available observations. Only the
listed coordinates of a word are available at a source.
-/

namespace ThreeFans

abbrev Words (A : Type) := Nat → Nat → A

def Own {A : Type} (G : Network) (bits : Nat → Nat) (x y : Words A) (v : Nat) : Prop :=
  ∀ i < G.inputs, (G.demand i).src = v → ∀ a < bits i, x i a = y i a

def Seen {A : Type} (G : Network) (receiver : Edge → Nat → Nat → Nat)
    (send : Words A → Edge → Nat → Nat → A)
    (x y : Words A) (v stop : Nat) : Prop :=
  ∀ e ∈ G.links, ∀ t < stop, ∀ j < e.cap,
    receiver e t j = v → send x e t j = send y e t j

structure FixedCode (A : Type) (G : Network) (bits : Nat → Nat) (rounds : Nat) where
  sender : Edge → Nat → Nat → Nat
  receiver : Edge → Nat → Nat → Nat
  send : Words A → Edge → Nat → Nat → A
  incident : ∀ e ∈ G.links, ∀ t < rounds, ∀ j < e.cap,
    port (sender e t j) (receiver e t j) = edgeKey e
  causal : ∀ e ∈ G.links, ∀ t < rounds, ∀ j < e.cap, ∀ x y,
    Own G bits x y (sender e t j) →
    Seen G receiver send x y (sender e t j) t → send x e t j = send y e t j
  decode : ∀ i < G.inputs, ∀ x y,
    Own G bits x y (G.demand i).dst →
    Seen G receiver send x y (G.demand i).dst rounds →
    ∀ a < bits i, x i a = y i a

end ThreeFans

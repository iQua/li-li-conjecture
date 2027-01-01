import EraseCPU
namespace NineSites.Replay
def actualRemove : Data := unpackPoints (include_str "inputs" / "points.dat")
def tracesText : Nat → String
  | 1 => include_str "inputs" / "rm1.txt"
  | 3 => include_str "inputs" / "rm3.txt"
  | 2 => include_str "inputs" / "rm2.txt"
  | 9 => include_str "inputs" / "rm9.txt"
  | 10 => include_str "inputs" / "rm10.txt"
  | 11 => include_str "inputs" / "rm11.txt"
  | 190 => include_str "inputs" / "rm190.txt"
  | 191 => include_str "inputs" / "rm191.txt"
  | _ => ""

theorem acceptRemove :
    Erase.test actualRemove (Erase.pieces actualRemove tracesText) Erase.steps = true := by
  native_decide

#print axioms acceptRemove
end NineSites.Replay

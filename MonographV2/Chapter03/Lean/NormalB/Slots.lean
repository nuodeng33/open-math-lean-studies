module

public import NormalB.Readout

/-! Explicit mutual conversion with the original 33 coefficients, including both ordered degree-12 operands. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type}

def parse (w : Slots K) : Data K :=
  let o : Oct K := ⟨w 0,w 1,w 2,w 3⟩
  let d : Dodec K := ⟨o,((w 4,w 5),w 6),(w 7,w 8)⟩
  let s : Twenty K := ⟨d,(((w 9,w 10),w 11),w 12),((w 13,w 14),w 15)⟩
  let f : Final K := ⟨s,((((w 16,w 17),w 18),w 19),w 20),(((w 21,w 22),w 23),w 24)⟩
  ⟨f,w 25,((((((w 26,w 27),w 28),w 29),w 30),w 31),w 32)⟩

def write (p : Data K) : Slots K :=
  ![p.chain.old.old.old.g,p.chain.old.old.old.d,p.chain.old.old.old.a,
    p.chain.old.old.old.b,p.chain.old.old.x.1.1,p.chain.old.old.x.1.2,
    p.chain.old.old.x.2,p.chain.old.old.y.1,p.chain.old.old.y.2,
    p.chain.old.x.1.1.1,p.chain.old.x.1.1.2,p.chain.old.x.1.2,
    p.chain.old.x.2,p.chain.old.y.1.1,p.chain.old.y.1.2,
    p.chain.old.y.2,p.chain.x.1.1.1.1,p.chain.x.1.1.1.2,
    p.chain.x.1.1.2,p.chain.x.1.2,p.chain.x.2,
    p.chain.y.1.1.1,p.chain.y.1.1.2,p.chain.y.1.2,
    p.chain.y.2,p.offset,p.weights.1.1.1.1.1.1,
    p.weights.1.1.1.1.1.2,p.weights.1.1.1.1.2,p.weights.1.1.1.2,
    p.weights.1.1.2,p.weights.1.2,p.weights.2]

theorem parse_write (p : Data K) : parse (write p) = p := rfl

theorem write_parse (w : Slots K) : write (parse w) = w := by
  funext i; fin_cases i <;> rfl

def dataEquiv : Slots K ≃ Data K where
  toFun := parse
  invFun := write
  left_inv := write_parse
  right_inv := parse_write

end
end MultiplicationBudget.NormalB

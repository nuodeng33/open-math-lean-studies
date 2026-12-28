module

public import AffineB.Gates

/-! The centered program and its flag coordinates agree everywhere. Recovering a particular program needs exactly the prefix guard. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K]

def forward (x : Params K) : Flags K :=
  let z := toGates x
  (prefixData z.1,convert z.1 z.2)

def inverse (x : Flags K) : Params K :=
  let s := backwards x.1
  packGates (s,undo s x.2)

def pivot (x : Params K) := (toGates x).1.h

theorem forward_guard (x : Params K) : (forward x).1.h = pivot x := rfl

theorem forward_value (x : Params K) :
    output (forward x).1 (forward x).2 = Y x.1 x.2.1 x.2.2 :=
  (full_identity _ _).trans (value_gates _)

variable [CharZero K]

theorem inverse_guard (x : Flags K) : pivot (inverse x) = x.1.h := by
  simp only [pivot,inverse,gates_right,Source.h,backwards,reread,Prefix.h]

theorem inverse_forward (x : Params K) (hx : pivot x ≠ 0) : inverse (forward x) = x := by
  simp only [inverse,forward,back_source _ hx,undo_convert]
  exact gates_left _

theorem forward_inverse (x : Flags K) (hx : x.1.h ≠ 0) : forward (inverse x) = x := by
  simp only [forward,inverse,gates_right,back_prefix _ hx,convert_undo]

theorem inverse_value (x : Flags K) (hx : x.1.h ≠ 0) :
    Y (inverse x).1 (inverse x).2.1 (inverse x).2.2 = output x.1 x.2 := by
  rw [← forward_value,forward_inverse _ hx]

def coordinateChange : {x : Params K // pivot x ≠ 0} ≃ {x : Flags K // x.1.h ≠ 0} where
  toFun x := ⟨forward x,x.property⟩
  invFun x := ⟨inverse x,(inverse_guard x.val).symm ▸ x.property⟩
  left_inv x := Subtype.ext (inverse_forward _ x.property)
  right_inv x := Subtype.ext (forward_inverse _ x.property)

end
end MultiplicationBudget.AffineB

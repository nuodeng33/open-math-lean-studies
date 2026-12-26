import BRingGates

/-! The centered program and its flag coordinates agree everywhere. Recovering a particular program needs exactly the prefix guard. -/
namespace MultiplicationBudget.BOrderedRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K]

def forward (x : Params K) : Flags K :=
  let z := toGates x
  (prefixData z.1,convert z.1 z.2)

def inverse [Algebra ℚ K] (x : Flags K) (j:K) : Params K :=
  let s := backwards x.1 j
  packGates (s,undo s x.2)

def pivot (x : Params K) := (toGates x).1.h

theorem forward_guard (x : Params K) : (forward x).1.h = pivot x := rfl

theorem forward_value (x : Params K) :
    output (forward x).1 (forward x).2 = Y x.1 x.2.1 x.2.2 :=
  (full_identity _ _).trans (value_gates _)

variable [Algebra ℚ K]

theorem inverse_guard (x : Flags K) (j:K) : pivot (inverse x j) = x.1.h := by
  simp only [pivot,inverse,gates_right,Source.h,backwards,reread,Prefix.h]

theorem inverse_forward (x : Params K) (j:K) (hx : pivot x*j=1) : inverse (forward x) j = x := by
  simp only [inverse,forward,back_source _ _ hx,undo_convert]
  exact gates_left _

theorem forward_inverse (x : Flags K) (j:K) (hx : x.1.h*j=1) : forward (inverse x j) = x := by
  simp only [forward,inverse,gates_right,back_prefix _ _ hx,convert_undo]

theorem inverse_value (x : Flags K) (j:K) (hx : x.1.h*j=1) :
    Y (inverse x j).1 (inverse x j).2.1 (inverse x j).2.2 = output x.1 x.2 := by
  rw [← forward_value,forward_inverse _ _ hx]


-- Keep the unit witness as a coordinate of the localized scheme.
def coordChange : {x : Params K × K // pivot x.1*x.2=1} ≃ {x : Flags K × K // x.1.1.h*x.2=1} where
  toFun x := ⟨(forward x.val.1,x.val.2),x.property⟩
  invFun x := ⟨(inverse x.val.1 x.val.2,x.val.2),by rw [inverse_guard];exact x.property⟩
  left_inv x := Subtype.ext (Prod.ext (inverse_forward _ _ x.property) rfl)
  right_inv x := Subtype.ext (Prod.ext (forward_inverse _ _ x.property) rfl)

end
end MultiplicationBudget.BOrderedRing

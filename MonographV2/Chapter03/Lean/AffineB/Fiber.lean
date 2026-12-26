module

public import AffineB.Open

/-! Exact identification of the affine and original centered fibers. The field and label are arbitrary subject to the explicitly tested exclusion of the two bad hypersurfaces. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

def Fiber {R : Type} [CommRing R] (y : Labels R) := {x : Labels R // F x = NormalB.target y}

variable {K : Type} [Field K] {y : Labels K}

def mapRaw (x : rawFiber (NormalB.target y)) : Fiber y :=
  ⟨encode (forward x.val),by
    rw [F_eq,decode_encode,forward_value]
    exact x.property⟩

lemma raw_guard (hy : Clear y) (x : rawFiber (NormalB.target y)) : pivot x.val ≠ 0 := by
  have e : source (slots x.val) = NormalB.target y := by
    change Y (params (slots x.val)).1 (params (slots x.val)).2.1
      (params (slots x.val)).2.2 = _
    rw [params_slots]
    exact x.property
  have g := hy.raw _ e
  rwa [guard_params,params_slots] at g

variable [CharZero K]

def mapFlag (hy : Clear y) (x : Fiber y) : rawFiber (NormalB.target y) :=
  ⟨inverse (decode x.val),by
    rw [inverse_value (decode x.val) (hy.flag _ x.property),← F_eq]
    exact x.property⟩

def matchFiber (hy : Clear y) : rawFiber (NormalB.target y) ≃ Fiber y where
  toFun := mapRaw
  invFun := mapFlag hy
  left_inv x := Subtype.ext (by
    change inverse (decode (encode (forward x.val))) = x.val
    rw [decode_encode,inverse_forward _ (raw_guard hy x)])
  right_inv x := Subtype.ext (by
    change encode (forward (inverse (decode x.val))) = x.val
    rw [forward_inverse (decode x.val) (hy.flag _ x.property),encode_decode])

def reduced (hy : Clear y) : reducedFiber (NormalB.target y) ≃ Fiber y :=
  (reduceFiber _).symm.trans (matchFiber hy)

end
end MultiplicationBudget.AffineB

module

public import AQuadricParam.Variables
public import Mathlib.Tactic.FinCases

/-! The finite label evaluation commutes with field embeddings, so a real
input satisfying the principal-open test remains admissible after
complexification. No specialization of a whole fraction field is needed. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricTransfer
open AQuadric AQuadricParam
open scoped Classical
noncomputable section

variable {K L : Type*} [Field K] [Field L]

def mapInput (φ : K →+* L) (d : Input K) : Input L where
  κ := φ d.κ
  a := φ d.a
  b := φ d.b
  S i := φ (d.S i)
  R i := φ (d.R i)

theorem value_mapInput (φ : K →+* L) (d : Input K) (i : Label) :
    value (mapInput φ d) i = φ (value d i) := by
  rcases i with i | i
  · fin_cases i <;> rfl
  · rcases i with i | i <;> rfl

variable [CharZero K] [CharZero L]

theorem specialize_mapInput (φ : K →+* L) (d : Input K) :
    specialize (mapInput φ d) = φ.comp (specialize d) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [specialize]
  · intro i
    simp [specialize,value_mapInput]

theorem principal_nonzero_mapInput (φ : K →+* L) (d : Input K) (P : Parameters)
    (h : specialize d P ≠ 0) : specialize (mapInput φ d) P ≠ 0 := by
  rw [specialize_mapInput, RingHom.comp_apply]
  exact fun hz => h (φ.injective (by simpa using hz))

end
end MultiplicationBudget.AQuadricTransfer

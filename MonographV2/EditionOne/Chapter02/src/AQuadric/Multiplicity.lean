module

public import AQuadric.Conic
public import Mathlib.Algebra.Polynomial.RingDivision

/-! A-QUADRIC-INFINITY. Exact orders of the four zeros on the projective boundary, over any characteristic-zero field. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜)

def affineDivisor : 𝕜[X] :=
  ((C (16*d.q) * (X-C 0)^3) * (X-C (d.p/2))) * (X-C (d.T/d.q))

def reciprocalDivisor : 𝕜[X] :=
  (C 8 * (C 2-C d.p*X) * (C d.q-C d.T*X)) * (X-C 0)^3

theorem affine_eval (h : d.General) (s : 𝕜) :
    d.affineDivisor.eval s = d.boundary s 1 := by
  have := h.q
  simp only [affineDivisor,eval_mul,eval_C,eval_pow,eval_sub,eval_X,sub_zero,factors]
  field_simp
  ring

omit [CharZero 𝕜] in
lemma flat_zero (s : 𝕜) : d.quart s 0 0 = 0 ∧ d.quart 0 s 0 = 0 := by
  simp [quart]

theorem reciprocal_eval (s : 𝕜) :
    d.reciprocalDivisor.eval s = d.boundary 1 s := by
  simp only [reciprocalDivisor,eval_mul,eval_C,eval_pow,eval_sub,eval_X,sub_zero,factors]
  ring

theorem zero_iff (h : d.General) (s : 𝕜) :
    d.boundary s 1 = 0 ↔ s = 0 ∨ s = d.p/2 ∨ s = d.T/d.q := by
  rw [←affine_eval _ h]
  simp [affineDivisor,h.q,sub_eq_zero,or_assoc]

theorem affine_orders [DecidableEq 𝕜] (h : d.General) (s : 𝕜) :
    rootMultiplicity s d.affineDivisor =
      (if s = 0 then 3 else 0) + (if s = d.p/2 then 1 else 0) +
      (if s = d.T/d.q then 1 else 0) := by
  have hq : (C (16*d.q) : 𝕜[X]) ≠ 0 := C_ne_zero.mpr (mul_ne_zero (by norm_num) h.q)
  have hm := mul_ne_zero hq (pow_ne_zero 3 (X_sub_C_ne_zero (0:𝕜)))
  have hn := mul_ne_zero hm (X_sub_C_ne_zero (d.p/2))
  rw [affineDivisor,rootMultiplicity_mul (mul_ne_zero hn (X_sub_C_ne_zero _)),
    rootMultiplicity_mul hn,rootMultiplicity_mul hm,rootMultiplicity_C,zero_add,
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  by_cases hs : s = 0
  · rw [hs,rootMultiplicity_X_sub_C_pow,ite_eq_left rfl]
  rw [rootMultiplicity_eq_zero (show ¬IsRoot ((X-C 0 : 𝕜[X])^3) s by
    simp [IsRoot,hs]),ite_eq_right hs]

theorem reciprocal_order (h : d.General) :
    rootMultiplicity 0 d.reciprocalDivisor = 3 := by
  let Y := C 8 * (C 2-C d.p*X) * (C d.q-C d.T*X)
  have hn : ¬IsRoot Y 0 := by simp [Y,IsRoot,h.q]
  have he : Y ≠ 0 := by intro hh;apply hn;rw [hh];simp [IsRoot]
  exact (rootMultiplicity_mul_X_sub_C_pow he).trans (by rw [rootMultiplicity_eq_zero hn,zero_add])

end Input

end
end MultiplicationBudget.AQuadric

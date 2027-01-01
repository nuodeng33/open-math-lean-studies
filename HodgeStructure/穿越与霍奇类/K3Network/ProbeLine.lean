import ProbeRows
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KSProbe
open Matrix
variable {K P : Type} [Field K]

/-- The same line is detected on both sides. No adjoint relation is needed. -/
theorem eigenLine (V U : Module.End K (P → K)) (l : P → K) (μ : K)
    (hl : l ≠ 0) (hm : μ ≠ 0)
    (h : ∀ i j, V l i * U l j = μ * l i * l j) :
    Module.End.HasEigenvector (V.comp U) μ l := by
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! he
    exact hl (funext he)
  have hv : V l i ≠ 0 := by
    intro e
    have q := h i i
    rw [e, zero_mul] at q
    exact mul_ne_zero (mul_ne_zero hm hi) hi q.symm
  have he : l i • U l = U l i • l := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hv
    rw [mul_left_comm, h i j, ← mul_assoc (V l i), h i i]
    ring
  have he' := congrArg V he
  rw [map_smul, map_smul] at he'
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hl⟩
  funext j
  have q := congrFun he' j
  simp only [LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul] at q ⊢
  apply mul_left_cancel₀ hi
  rw [q, mul_comm (U l i), h j i]
  ring

def scale (f x c : K) : K := c * f / (f ^ 2 - x)

def ratio (f g x : K) : K := f * (g ^ 2 - x) / (g * (f ^ 2 - x))

theorem ratioNe (f g x : K) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : f ^ 2 ≠ x) (ht : g ^ 2 ≠ x) :
    ratio f g x ≠ 0 :=
  div_ne_zero (mul_ne_zero hf (sub_ne_zero.mpr ht))
    (mul_ne_zero hg (sub_ne_zero.mpr hs))

theorem ratioInj (f g x y : K) (hf : f ≠ 0) (hg : g ≠ 0)
    (hs : f ^ 2 ≠ x) (ht : f ^ 2 ≠ y) (hd : f ^ 2 ≠ g ^ 2)
    (h : ratio f g x = ratio f g y) :
    x = y := by
  have hx := sub_ne_zero.mpr hs
  have hy := sub_ne_zero.mpr ht
  have he := (div_eq_div_iff (mul_ne_zero hg hx) (mul_ne_zero hg hy)).mp h
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hf hg) (sub_ne_zero.mpr hd))
  rw [mul_zero]
  calc
    _ = f * (g ^ 2 - y) * (g * (f ^ 2 - x)) -
        f * (g ^ 2 - x) * (g * (f ^ 2 - y)) := by ring
    _ = 0 := sub_eq_zero.mpr he.symm

theorem scaleRatio (f g x c : K) (hg : g ≠ 0) (hs : f ^ 2 ≠ x) (ht : g ^ 2 ≠ x) :
    scale f x c = scale g x c * ratio f g x := by
  have hx := sub_ne_zero.mpr hs
  have hy := sub_ne_zero.mpr ht
  unfold scale ratio
  field_simp

def part (z : K) (a b : P → K) : Matrix P P K :=
  z • vecMulVec a b

theorem detect (f g x c : K) (l : P → K) (V U : Module.End K (P → K))
    (hf : f ≠ 0) (hg : g ≠ 0) (hs : f ^ 2 ≠ x) (ht : g ^ 2 ≠ x)
    (hc : c ≠ 0) (hl : l ≠ 0)
    (h : part (scale f x c) l l = part (scale g x c) (V l) (U l)) :
    Module.End.HasEigenvector (V.comp U) (ratio f g x) l := by
  apply eigenLine _ _ _ _ hl (ratioNe _ _ _ hf hg hs ht)
  intro i j
  have he := congrArg (fun A : Matrix P P K => A i j) h
  simp only [part, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply] at he
  rw [scaleRatio _ g _ _ hg hs ht] at he
  apply mul_left_cancel₀
    (show scale g x c ≠ 0 from div_ne_zero (mul_ne_zero hc hg) (sub_ne_zero.mpr ht))
  rw [← he]
  ring

end KSProbe

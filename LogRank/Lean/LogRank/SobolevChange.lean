module

public import LogRank.SobolevMixer

/-! A change of the filter is small on separated inputs.
The loss does not grow with the degree cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

theorem move_left (hf : FilterStep (kernel v) t P) (j : ℕ)
    (x y : Coef Z d) :
    en (blend (probeAt v j) *ᵥ Moment.tens x y -
      blend (probeAt v j) *ᵥ Moment.tens (P *ᵥ x) y) ≤
      8 * (t*(amp j)^2) * (en x * en y) := by
  obtain ⟨C,hC,hc⟩ := origin v j
  have ht := hf.pos
  apply en_dual _ (mul_nonneg (by positivity) (mul_nonneg (en_nn _) (en_nn _)))
  intro z
  rw [dotProduct_sub,probeAt,apply_kernel hC,apply_kernel hC,
    dotProduct_comm (P *ᵥ x) _,adjoint P,hf.symm,dotProduct_comm _ x,← dotProduct_sub]
  have hb := hf.res (attached y (C *ᵥ z))
  apply (Angle.cs _ _).trans
  change en x * _ ≤ _
  have hl := (attached_bound y (C *ᵥ z)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc z) (en_nn y)) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hl ht.le))
    (en_nn x)).trans_eq (by ring)

theorem move_pair (hv : central v) (hf : FilterStep (kernel v) t P) (j : ℕ) :
    PairCost (blend (probeAt v j) - blend (probeAt v j) * kronecker Pᵀ Pᵀ)
      (32*(t*(amp j)^2)) := by
  intro x y
  rw [sub_mulVec, ← mulVec_mulVec,kron_tens,hf.symm,en_pair]
  apply (en_tri _ (blend (probeAt v j) *ᵥ Moment.tens (P *ᵥ x) y) _).trans
  have he : en (blend (probeAt v j) *ᵥ Moment.tens (P *ᵥ x) y -
      blend (probeAt v j) *ᵥ Moment.tens (P *ᵥ x) (P *ᵥ y)) ≤
        8*(t*(amp j)^2)*(en y * en x) := by
    rw [blend_swap hv j (P *ᵥ x) y,blend_swap hv j (P *ᵥ x) (P *ᵥ y)]
    have hp := hf.pos
    exact (move_left hf j _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hf.short x) (en_nn _)) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add (move_left hf j x y) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem stack_change (hv : central v) (hf : FilterStep (kernel v) t P) (j h : ℕ) :
    PairCost (stack (blend (probeAt v j)) h -
      stack (blend (probeAt v j) * kronecker Pᵀ Pᵀ) h)
        (32^(h+1)*(t*(amp j)^2)) := by
  have hr := cost_one hf.short.trans
  have hs : Cost (blend (probeAt v j)) 8 := blend_bound (shrinks _ _).short
  have ht : Cost (blend (probeAt v j) * kronecker Pᵀ Pᵀ) 8 := by
    simpa only [mul_one] using hs.comp (hr.kron hr zero_le_one) (by norm_num)
  have hp := hf.pos
  have hc := stack_diff (by norm_num) (by positivity) hs ht (move_pair hv hf j) h
  rw [pow_succ,mul_assoc]
  norm_num at hc
  exact hc

end LogRank.Square.Fast.Sobolev

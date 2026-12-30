module

public import LogRank.BrookFireZero
public import LogRank.BrookFireActual

/-! The full differential operator and its positive-branch remainder at physical scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
open Fire
variable {Z : Type} [Fintype Z] {D d N : ℕ} {u : Coef Z D} {L s t : ℝ}
variable {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)}

theorem fire_remainder (hu : central u) (hd : 2 ≤ d) (hL : 4 ≤ L)
    (hpow : fireConstant*(d:ℝ)^3 ≤ L^32) (_ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let g₀ := fun i => g (band u N i) t
    |bracket d Y (fire (changeProduct (Q u)) d w (nozzle (√(d:ℝ)*L) V₀) V₀
      (fun i => ((√(b₀ i) : ℝ):ℂ) • H i) -
      raiseOne (fun i => (V₀ i:ℂ) • (((√(b₀ i) : ℝ):ℂ) • H i)))| ≤
      ((2:ℝ)^160)⁻¹ * √(sqMean d Y + load d g₀ Y) * √(vsq d H) := by
  dsimp only
  rw [fire_eq _ _ _ _ _ _ hh,add_sub_cancel_left]
  exact actual_sum hu hd hL hpow ht hy hh

private theorem fire_abs {x y X Y : ℝ} (hx : |x-y| ≤ ((2:ℝ)^160)⁻¹ * X * Y)
    (hy : |y| ≤ X * Y) (hp : 0 ≤ X) (hq : 0 ≤ Y) :
    |x| ≤ 4 * X * Y := by
  have ht : ((2:ℝ)^160)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hp) hq
  have hh := abs_add_le (x-y) y
  rw [sub_add_cancel] at hh
  linarith only [hh,hx,hy,hu,mul_nonneg hp hq]

theorem fire_le (hu : central u) (hd : 2 ≤ d) (hL : 4 ≤ L)
    (hpow : fireConstant*(d:ℝ)^3 ≤ L^32) (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let g₀ := fun i => g (band u N i) t
    |bracket d Y (fire (changeProduct (Q u)) d w (nozzle (√(d:ℝ)*L) V₀) V₀
      (fun i => ((√(b₀ i) : ℝ):ℂ) • H i))| ≤
      4 * √(sqMean d Y + load d g₀ Y) * √(vsq d H) := by
  have he := fire_remainder hu hd hL hpow ht₀ ht hy hh
  dsimp only at he ⊢
  rw [bracket_sub_right] at he
  have hv (i : Key Z D) : |timeV u N t i| ≤ 1 := by
    rw [timeV,abs_of_pos (V_pos _ _)]
    exact V_le_one _ _
  exact fire_abs he (leading_le (b := timeB u N t) (g := timeG u N t) (by omega)
    hv (fun _ => (b_pos _ _).le) (fun _ => b_le_g _ _) hy hh)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem fire_estimate (hu : central u) (hd : 2 ≤ d) (hL : 4 ≤ L)
    (hpow : fireConstant*(d:ℝ)^3 ≤ L^32) (ht₀ : 0 ≤ t) (ht : t ≤ bandTime (N+1)) :
    FireEstimate u d L N t where
  remainder := fire_remainder hu hd hL hpow ht₀ ht
  le := fire_le hu hd hL hpow ht₀ ht

end LogRank.Square.Fast.Brook

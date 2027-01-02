module

public import LogRank.ThermoLinear
public import LogRank.CelsiusStep

/-! Self-adjoint diagonal multipliers and the heat budget for a test field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}
open Celsius

theorem tint_adjoint {k : ℕ} (u : I → ℝ) (hq : Within k Q) (hk : k ≤ d)
    {F : FieldOf I} (hf : Within d F) :
    bracket d (tintField u Q) F = bracket d Q (tintField u F) := by
  refine hq.by_letter (fun n P => n ≤ d → ∀ F, Within d F →
    bracket d (tintField u P) F = bracket d P (tintField u F)) ?_ ?_ ?_ hk F hf
  · intro _ c _ U hu
    have he : (fun _ : I → ℂ => (c:ℂ)) = ((c:ℂ) • (1 : FieldOf I)) := by
      funext z
      simp
    rw [he]
    change bracket d ((c:ℂ) • (1 : FieldOf I)) U =
      bracket d ((c:ℂ) • (1 : FieldOf I)) (tintField u U)
    rw [bracket_smul_left,bracket_smul_left,bracket_symm d 1,
      bracket_symm d 1,bracket_tint_one u hu le_rfl]
  · intro l U V _ _ hu hv hl Z hz
    rw [Celsius.tint_add,bracket_add_left,bracket_add_left,hu hl Z hz,hv hl Z hz]
  intro l U i hu ih hl Z hz
  rw [Celsius.tint_mul,Celsius.tint_var,smul_mul_assoc,bracket_smul_left,
    creation_adjoint i (within_tint u hu) hz hl le_rfl,
    creation_adjoint i hu (within_tint u hz) hl le_rfl,
    part_tint u i hz,bracket_smul_right,ih (by omega) _ ((hz.part i).mono (by omega))]

omit [Fintype I] in
theorem heat_zero (g : I → ℝ) (Q : FieldOf I) : heat 0 g Q = Q := by
  simpa only [heat,zero_mul,exp_zero] using Celsius.tint_one Q

theorem cool_load (hg : ∀ i, 0 ≤ g i) (ha : 0 < a) (hq : Within d Q) :
    sqMean d (heat (-a) g Q) + Brook.load d g (heat (-a) g Q) ≤
      (1 + a⁻¹)*sqMean d Q := by
  have hm := heat_mono hq le_rfl hg (neg_nonpos.mpr ha.le)
  have hn := heat_load_between hq le_rfl g (-a) 0
  rw [heat_zero] at hm
  rw [heat_zero,zero_sub,neg_neg] at hn
  rw [add_mul,one_mul]
  refine add_le_add hm ?_
  rw [← mul_le_mul_iff_right₀ ha,mul_inv_cancel_left₀ ha.ne']
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ Brook.load d g _ from
    sum_nonneg fun i _ => mul_nonneg (hg i) (sqMean_nn _))) hn
  exact le_mul_of_one_le_left ha.le (by linarith only [Real.add_one_le_exp 1])

end LogRank.Thermo

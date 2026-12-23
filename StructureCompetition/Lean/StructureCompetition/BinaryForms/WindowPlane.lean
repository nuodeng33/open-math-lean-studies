module

public import StructureCompetition.BinaryForms.TestPlane

/-! A real disk around the test direction lies in the angular interval of exponential flatness. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b t : ℝ} {z : ℂ}

theorem small_arg (hz : ‖z-1‖≤1/280) : |z.arg|≤3/500 := by
  have hu := (Complex.abs_re_le_norm (z-1)).trans hz
  have hv := (Complex.abs_im_le_norm (z-1)).trans hz
  rw [Complex.sub_re,Complex.one_re] at hu
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hv
  have hr : 279/280≤z.re := by linarith only [(abs_le.mp hu).1]
  have hp : 279/280≤‖z‖ := hr.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hi := Complex.abs_arg_le_pi_div_two_iff.mpr (show 0≤z.re by linarith only [hr])
  have hh := Real.mul_le_sin (abs_nonneg _) hi
  have he : sin |z.arg|≤|sin z.arg| := by
    rcases le_total 0 z.arg with hl|hl
    · rw [abs_of_nonneg hl]
      exact le_abs_self _
    rw [abs_of_nonpos hl,Real.sin_neg]
    exact neg_le_abs _
  rw [Complex.sin_arg,abs_div,abs_of_nonneg (norm_nonneg _)] at he
  have hn : |z.im|/‖z‖≤1/279 :=
    (div_le_div_iff₀ (by linarith only [hp]) (by norm_num)).mpr (by linarith only [hp,hv])
  have hk := (hh.trans he).trans hn
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hk
  linarith only [hk,Real.pi_lt_d2]

theorem plane_window (hz : ‖z-cis (t+π/4)‖≤1/280) :
    ∃ s∈verticalWindow t, z=radiusPoint (cis s) ‖z‖ := by
  have hh : ‖z/cis (t+π/4)-1‖≤1/280 := by
    rw [div_sub_one (cis_ne _),norm_div,circle_norm,div_one]
    exact hz
  obtain ⟨hl,hu⟩ := abs_le.mp (small_arg hh)
  exact ⟨_,⟨by linarith only [hl],by linarith only [hu,pi_pos]⟩,polar_around z (t+π/4)⟩

theorem CriticalFrame.window_plane (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P)
    (hc : d<2*(contacts d P).ncard) :
    ∃ σ : ℝ, |σ|=1 ∧ ∀ z : ℂ, ‖z-cis (t+π/4)‖≤1/280 →
      |planeForm d P z-σ*‖z‖^d|≤2*exp (-65*d/1000) := by
  obtain ⟨σ,hσ,he⟩ := h.window_sign hb ht hl hc
  refine ⟨σ,hσ,fun z hz => ?_⟩
  obtain ⟨s,hs,hz'⟩ := plane_window hz
  have hv : ‖z‖≤exp (1/280) := by
    have hh := norm_le_norm_sub_add z (cis (t+π/4))
    rw [circle_norm] at hh
    linarith only [hh,hz,Real.add_one_le_exp (1/280)]
  conv_lhs => arg 1;lhs;rw [hz',plane_eval]
  rw [mul_comm σ,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤‖z‖^d)]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv d) (he s hs)
    (abs_nonneg _) (by positivity)).trans
  rw [←Real.exp_natCast_mul,mul_left_comm,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [Nat.cast_nonneg d (α := ℝ)])) (by norm_num)

end
end StructureCompetition.BinaryForms

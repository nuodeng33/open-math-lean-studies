module

public import StructureCompetition.BinaryForms.ArcParameter
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Transfer an increasing angular match to the radial derivative of the logarithmic modulus. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {q : ℂ} {F : ℂ → ℂ} {t c : ℝ} {φ : ℝ → ℝ}

def radiusPoint (q : ℂ) (r : ℝ) := (r:ℂ)*q

theorem radius_one (q : ℂ) : radiusPoint q 1=q := by
  rw [radiusPoint,Complex.ofReal_one,one_mul]

theorem radius_norm (q : ℂ) (hq : ‖q‖=1) {r : ℝ} (hr : 0<r) :
    ‖radiusPoint q r‖=r := by
  rw [radiusPoint,norm_mul,hq,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem radius_deriv (q : ℂ) : HasDerivAt (radiusPoint q) q 1 := by
  have hh := ((hasDerivAt_id' (1:ℝ)).ofReal_comp).mul_const q
  rwa [Complex.ofReal_one,one_mul] at hh

theorem radius_limit (hq : ‖q‖=1) :
    Tendsto (radiusPoint q) (𝓝[<] 1) (𝓝[unitDisk] q) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (((radius_deriv q).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mono_right
      (le_of_eq (congrArg (𝓝 ·) (radius_one q)))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
  exact mem_disk.mpr ((radius_norm q hq hr.1).trans_lt hr.2)

theorem radial_transfer (hφ : HasDerivAt φ c t) (hc : 0<c)
    (hd : DifferentiableAt ℂ F (cis (φ t)))
    (he : ∀ᶠ u in 𝓝 t, F (cis (φ u))=cis u) :
    HasDerivAt (fun r => F (radiusPoint (cis (φ t)) r)) (c⁻¹ • cis t) 1 := by
  have hv := (deriv_cis (φ t)).scomp t hφ
  have ht := (hd.hasDerivAt.comp t hv).unique
    ((deriv_cis t).congr_of_eventuallyEq he)
  rw [Complex.real_smul] at ht
  have hl : deriv F (cis (φ t))*cis (φ t)=c⁻¹ • cis t := by
    rw [Complex.real_smul,Complex.ofReal_inv,←div_eq_inv_mul,eq_div_iff
      (Complex.ofReal_ne_zero.mpr hc.ne')]
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination ht
  rw [←hl]
  exact hd.hasDerivAt.comp_of_eq _ (radius_deriv _) (radius_one _).symm

theorem radial_log {g : ℝ → ℂ} (hg : HasDerivAt g (c • g 1) 1) (he : ‖g 1‖=1) :
    HasDerivAt (fun r => log ‖g r‖) c 1 := by
  have hv := hg.norm_sq
  rw [inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hv
  have ht := (hv.log (by rw [he];norm_num)).div_const 2
  simp only [Real.log_pow,Nat.cast_ofNat,he,one_pow,div_one,mul_div_cancel_left₀ _
    (by norm_num : (2:ℝ)≠0)] at ht
  exact ht

theorem radial_log_match (hφ : HasDerivAt φ c t) (hc : 0<c)
    (hd : DifferentiableAt ℂ F (cis (φ t)))
    (he : ∀ᶠ u in 𝓝 t, F (cis (φ u))=cis u) :
    HasDerivAt (fun r => log ‖F (radiusPoint (cis (φ t)) r)‖) c⁻¹ 1 := by
  have hh : F (radiusPoint (cis (φ t)) 1)=cis t := (congrArg F (radius_one _)).trans
    he.self_of_nhds
  exact radial_log (by rw [hh];exact radial_transfer hφ hc hd he) (hh ▸ circle_norm _)

end
end StructureCompetition.BinaryForms

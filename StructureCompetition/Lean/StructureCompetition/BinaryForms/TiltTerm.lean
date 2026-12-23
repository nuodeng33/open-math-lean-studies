module

public import StructureCompetition.BinaryForms.TiltWeights

/-! Uniform term estimates for the tilted derivative polynomial, including reflected and constant modes. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j k : ℕ} {A : ℕ → ℂ} {P : ℝ[X]} {s : ℝ} {w : ℂ}

theorem FourierData.coeff_two (ha : FourierData d P A) (hd : 0<d) (hf : Feasible d P)
    (hj : j≤d) : ‖A j‖≤2 := by
  have hh (a : ℕ) (hl : 2*a≤d) : ‖A a‖≤2 := by
    have hi := ha.amplitude_bound hd hf (show a∈Finset.range (d/2+1) from
      Finset.mem_range.mpr (by omega))
    have he := ha.mode_normalization a
    have hu : modeFactor d a≤2 := by unfold modeFactor;split <;> norm_num
    linarith only [he,mul_le_mul hu hi (abs_nonneg _) (by norm_num)]
  rcases le_or_gt (2*j) d with hl|hl
  · exact hh _ hl
  have hv := hh (d-j) (by omega)
  rwa [ha.reflection j hj,Complex.norm_conj] at hv

theorem Dominant.tilt_all (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hu : s≤relativeMode d k) (hj : j≤d) :
    ‖A j‖*tiltRadius s^j≤(d+1:ℝ)*tiltRadius s^k := by
  rcases le_total j k with hl|hl
  · exact g.tilt_weight ha hd hb hs hu hl
  obtain ⟨hp,hr⟩ := tilt_radius (show s∈Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩)
  have hh := ha.coeff_two hd (supporting_iff.mpr hb).2.1.le hj
  exact mul_le_mul (hh.trans (by linarith only [show (1:ℝ)≤d by exact_mod_cast hd]))
    (pow_le_pow_of_le_one hp hr.le hl) (pow_nonneg hp _) (by positivity)

theorem diff_mode_bound (hd : 0<d) (A : ℕ → ℂ) (hj : j≤d) :
    ‖diffMode d A j/(d:ℂ)‖≤‖A j‖ := by
  have ht : |mode d j|≤d := by
    unfold mode
    have he : (j:ℝ)≤d := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith only [he],by linarith only [Nat.cast_nonneg j (α := ℝ)]⟩
  rw [diffMode,norm_div,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem Dominant.tilt_term (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hu : s≤relativeMode d k) (hw : ‖w‖=tiltRadius s) (hj : j≤d) :
    ‖diffMode d A j/d*w^(d-j)‖≤(d+1:ℝ)*tiltRadius s^k := by
  rw [norm_mul,norm_pow,hw]
  have hp := tilt_positive hs
  apply (mul_le_mul_of_nonneg_right (diff_mode_bound hd A hj) (pow_nonneg hp.le _)).trans
  have he := g.tilt_all ha hd hb hs hu (show d-j≤d by omega)
  rwa [ha.reflection j hj,Complex.norm_conj] at he

end
end StructureCompetition.BinaryForms

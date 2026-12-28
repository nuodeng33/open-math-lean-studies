module

public import StructureCompetition.BinaryForms.ModeBound

/-! A top harmonic pairs by evaluation at the imaginary unit, so every lower homogeneous cosine is orthogonal to it. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]}

theorem wave_eval (hp : Form d P) (a : ℝ) :
    pair d (wave d a) P=(cis a * Polynomial.aeval Complex.I P).re := by
  have he : Polynomial.aeval Complex.I P =
      ∑ j∈Finset.range (d+1), (P.coeff j:ℂ)*Complex.I^j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
    simp [map_sum]
  rw [he,Finset.mul_sum,Complex.re_sum,pair]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [wave_coeff,mul_left_comm,Complex.re_ofReal_mul,←cis_half,←cis_mul,←cis_add,cis_real]
  field_simp [(weight_pos d hj).ne']

theorem padded_orthogonal (hk : k<d) (he : Even (d-k)) (a s : ℝ) :
    pair d (wave d a) (paddedWave d k s)=0 := by
  have h₀ : (d-k)/2≠0 := by rw [Nat.even_iff] at he;omega
  rw [wave_eval (padded_form hk.le he s),paddedWave,radial,map_mul,map_pow,map_add,map_one,
    map_pow,aeval_X,Complex.I_sq,add_neg_cancel,zero_pow h₀,mul_zero,mul_zero,Complex.zero_re]

theorem difference_lower (hd : 0<d) (a : ℝ) (ho : pair d (wave d a) P=0) :
    2^(d-1)/4≤energy d ((1/2:ℝ) • (P-wave d a)) := by
  rw [energy_scale,energy_difference,pair_comm,ho,wave_energy hd]
  linarith only [energy_nonneg d P]

end
end StructureCompetition.BinaryForms

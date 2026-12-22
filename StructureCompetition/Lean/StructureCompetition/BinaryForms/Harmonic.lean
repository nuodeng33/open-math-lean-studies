module

public import StructureCompetition.BinaryForms.RadialMax

/-! The whole harmonic orbit as explicit real polynomials, with arbitrary phase. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem cis_add (s t : ℝ) : cis (s+t)=cis s * cis t := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem cis_mul (j : ℕ) (t : ℝ) : cis (j*t)=cis t ^ j := by
  rw [cis,cis,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]

theorem cis_real (t : ℝ) : (cis t).re=cos t := Complex.exp_ofReal_mul_I_re t

theorem cis_half : cis (π/2)=Complex.I := by
  rw [cis,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

theorem cis_cartesian (t : ℝ) : cis t=sin t * Complex.I + (cos t:ℂ) := by
  rw [cis,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,add_comm]

def wave (d : ℕ) (a : ℝ) :=
  ∑ j ∈ Finset.range (d+1), C (cos (a+j*(π/2)) * (d.choose j : ℝ)) * X^j

theorem wave_form (d : ℕ) (a : ℝ) : Form d (wave d a) := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem wave_coeff (d j : ℕ) (a : ℝ) :
    (wave d a).coeff j=cos (a+j*(π/2)) * (d.choose j : ℝ) := by
  rw [wave,finsetSum_coeff,Finset.sum_eq_single j,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ ne
    rw [coeff_C_mul_X_pow,ite_eq_right ne.symm]
  intro hn
  rw [Finset.mem_range] at hn
  rw [Nat.choose_eq_zero_of_lt (by omega : d<j),Nat.cast_zero,mul_zero,map_zero,zero_mul,coeff_zero]

theorem wave_value (d : ℕ) (a x y : ℝ) :
    hom d (wave d a) x y=(cis a * ((y:ℂ)*Complex.I + x)^d).re := by
  rw [add_pow,Finset.mul_sum,Complex.re_sum,hom]
  apply Finset.sum_congr rfl
  intro j _
  have he : cis a * (((y:ℂ)*Complex.I)^j * x^(d-j) * d.choose j) =
      cis (a+j*(π/2)) * ↑((d.choose j:ℝ)*x^(d-j)*y^j) := by
    rw [cis_add,cis_mul,cis_half,mul_pow]
    push_cast
    ring
  rw [wave_coeff,he,Complex.re_mul_ofReal,cis_real]
  ring

theorem wave_trace (d : ℕ) (a t : ℝ) : traceForm d (wave d a) t=cos (a+d*t) := by
  rw [traceForm,wave_value,←cis_cartesian,←cis_mul,←cis_add,cis_real]

theorem wave_feasible (d : ℕ) (a : ℝ) : Feasible d (wave d a) := by
  refine (spectral_le_iff _ _ _).mpr (fun t => ?_)
  rw [wave_trace]
  exact abs_cos_le_one _

theorem wave_spectral {d : ℕ} (hd : 0<d) (a : ℝ) : spectral d (wave d a)=1 := by
  refine le_antisymm (wave_feasible _ _) ?_
  have h := trace_le d (wave d a) (-a/d)
  rwa [wave_trace,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),add_neg_cancel,
    cos_zero,abs_one] at h

end
end StructureCompetition.BinaryForms

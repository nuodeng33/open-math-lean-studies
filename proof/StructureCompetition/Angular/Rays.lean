module

public import StructureCompetition.Angular.ProductComponents
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The real plane is identified with the complex line, with positive rays parametrized by angles. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def ray (t : ℝ) : ℂ := Complex.exp (t*Complex.I)

theorem ray_norm (t : ℝ) : ‖ray t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem ray_ne (t : ℝ) : ray t≠0 := norm_ne_zero_iff.mp ((ray_norm t).trans_ne one_ne_zero)

theorem ray_re (t : ℝ) : (ray t).re=cos t := Complex.exp_ofReal_mul_I_re _

theorem ray_im (t : ℝ) : (ray t).im=sin t := Complex.exp_ofReal_mul_I_im _

theorem ray_zero : ray 0=1 := by simp [ray]

theorem ray_pi : ray π= -1 := Complex.exp_pi_mul_I

theorem ray_add (s t : ℝ) : ray (s+t)=ray s*ray t := by
  rw [ray,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem ray_half (t : ℝ) : ray (t+π)= -ray t := by rw [ray_add,ray_pi,mul_neg_one]

theorem ray_continuous : Continuous ray := by unfold ray;fun_prop

theorem ray_arg (z : ℂ) : ‖z‖ • ray z.arg=z := by
  rw [Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem ray_unit {z : ℂ} (hz : ‖z‖=1) : ray z.arg=z := by
  simpa only [hz,one_smul] using ray_arg z

theorem ray_eq_iff {s t : ℝ} : ray s=ray t ↔ ∃ n : ℤ, s=t+n*(2*π) := by
  rw [ray,ray,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  rw [←mul_assoc,←add_mul,mul_left_inj' Complex.I_ne_zero]
  exact_mod_cast Iff.rfl

theorem ray_period : Function.Periodic ray (2*π) :=
  fun x => ray_eq_iff.mpr ⟨1,by push_cast;ring⟩

theorem ray_period_inj {s t : ℝ} (he : ray s=ray t) (hl : |s-t|<2*π) : s=t := by
  obtain ⟨n,rfl⟩ := ray_eq_iff.mp he
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0<2*π)] at hl
  have hv : |(n:ℝ)|<1 := (mul_lt_mul_iff_left₀ (show 0<2*π by positivity)).mp
    (by rwa [one_mul])
  have hn : |n|<1 := by exact_mod_cast hv
  rw [show n=0 by obtain ⟨_,_⟩ := abs_lt.mp hn;omega,Int.cast_zero,zero_mul,add_zero]

def directed (z : ℂ) (t : ℝ) := z=‖z‖ • ray t

theorem directed_ray (t : ℝ) : directed (ray t) t := by rw [directed,ray_norm,one_smul]

theorem directed.mul {z w : ℂ} {s t : ℝ} (hz : directed z s) (hw : directed w t) :
    directed (z*w) (s+t) := by
  rw [directed,norm_mul,ray_add,mul_smul,←mul_smul_comm,←smul_mul_assoc,←hz,←hw]

end
end StructureCompetition.Angular

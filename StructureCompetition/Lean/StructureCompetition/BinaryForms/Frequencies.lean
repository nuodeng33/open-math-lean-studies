module

public import StructureCompetition.BinaryForms.Sites

/-! The real cosine power expansion, retaining both signed frequencies in the binomial sum. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

def mode (d j : ℕ) := (d:ℝ)-2*j

theorem cis_zero : cis 0=1 := by simp [cis]

theorem cis_pi : cis π= -1 := Complex.exp_pi_mul_I

theorem cis_neg (t : ℝ) : cis (-t)=(cis t)⁻¹ := by
  rw [cis,cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

theorem cis_ne (t : ℝ) : cis t≠0 := Complex.exp_ne_zero _

theorem cis_sub (s t : ℝ) : cis (s-t)=cis s/cis t := by
  rw [sub_eq_add_neg,cis_add,cis_neg,div_eq_mul_inv]

theorem cis_sym (t : ℝ) : cis (-t)+cis t=2*(cos t:ℂ) := by
  rw [cis_cartesian,cis_cartesian,sin_neg,cos_neg,Complex.ofReal_neg]
  ring

theorem mode_value {d j : ℕ} (hj : j≤d) (t : ℝ) :
    cis (-t)^j*cis t^(d-j)=cis (mode d j*t) := by
  rw [←cis_mul,←cis_mul,←cis_add,Nat.cast_sub hj,mode]
  congr 1
  ring

theorem mode_pi (d j : ℕ) : cis (mode d j*π)=(-1:ℂ)^d := by
  rw [mode,sub_mul,cis_sub,cis_mul,cis_pi,mul_comm 2,mul_assoc,cis_mul,
    two_mul,cis_add,cis_pi,neg_mul_neg,one_mul,one_pow,div_one]

theorem cosine_power (d : ℕ) (t : ℝ) :
    2^d*cos t^d=∑ j∈Finset.range (d+1), (d.choose j:ℝ)*cos (mode d j*t) := by
  have he : (cis (-t)+cis t)^d=((2^d*cos t^d:ℝ):ℂ) := by
    rw [cis_sym,mul_pow]
    push_cast
    rfl
  have hh := congrArg Complex.re he.symm
  rw [add_pow,Complex.re_sum,Complex.ofReal_re] at hh
  refine hh.trans (Finset.sum_congr rfl (fun j hj => ?_))
  rw [mode_value (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    ←Complex.ofReal_natCast,Complex.re_mul_ofReal,cis_real,mul_comm]

end
end StructureCompetition.BinaryForms

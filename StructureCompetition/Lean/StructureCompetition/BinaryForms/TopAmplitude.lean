module

public import StructureCompetition.BinaryForms.ChebIdentity

/-! Top harmonic amplitude from evaluation at i, with the exact bᵈ value for each Chebyshev form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a b : ℝ}

def topAmplitude (d : ℕ) (P : ℝ[X]) := ‖Polynomial.aeval Complex.I P‖ / 2^(d-1)

theorem imaginary_axis (s : ℝ) :
    Polynomial.aeval Complex.I (axis 1 s)=cis s := by
  rw [axis,atom,pow_one,lin,map_add,map_mul,aeval_X,aeval_C,aeval_C,cis_cartesian]
  simp only [Complex.coe_algebraMap,mul_comm]

theorem circle_norm (s : ℝ) : ‖cis s‖=1 := by
  rw [cis,Complex.norm_exp_ofReal_mul_I]

theorem imaginary_cheb (d : ℕ) (b s : ℝ) :
    Polynomial.aeval Complex.I (cheb (d+1) b s)=
      2^d*((b:ℂ)*cis s)^(d+1) := by
  induction d with
  | zero =>
    rw [cheb,map_smul,imaginary_axis]
    simp [Complex.real_smul]
  | succ d ih =>
    rw [cheb,map_sub,map_smul,map_mul,ih,imaginary_axis,map_mul,radial,map_pow,map_add,
      map_one,map_pow,aeval_X,Complex.I_sq,add_neg_cancel,zero_pow one_ne_zero,mul_zero,sub_zero]
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring

theorem cheb_amplitude (hd : 0<d) (ha : |a|=1) (hb : 0≤b) (s : ℝ) :
    topAmplitude d (a • cheb d b s)=b^d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [topAmplitude,map_smul,imaginary_cheb,norm_smul,Real.norm_eq_abs,ha,one_mul,norm_mul,
    norm_pow,norm_pow,norm_mul,circle_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,
    mul_one,Complex.norm_ofNat,Nat.succ_sub_one,mul_div_cancel_left₀ _ (by positivity)]

end
end StructureCompetition.BinaryForms

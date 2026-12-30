import KSFinalDyCyclic

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


def scan (a v : ℕ) : ℤ[X] →ₗ[ℤ] ℚ :=
  Polynomial.lsum fun j => (LinearMap.id : ℤ→ₗ[ℤ]ℤ).smulRight (w a (j+v))

theorem monomial_scan (a v j : ℕ) (b : ℤ) :
    scan a v (monomial j b)=w a (j+v)*(b:ℚ) := by
  rw [scan,lsum_apply,sum_monomial_index]
  · rw [LinearMap.smulRight_apply,LinearMap.id_apply,zsmul_eq_mul,mul_comm]
  exact map_zero _

theorem shift_scan (a v j : ℕ) (P : ℤ[X]) :
    scan a v (X^j*P)=scan a (j+v) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial k b =>
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,← pow_add,
      C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,monomial_scan,monomial_scan,
      show j+k+v=k+(j+v) by omega]

theorem scan_repeat (a v : ℕ) (P : ℤ[X]) :
    scan a (2^a+v) P=scan a v P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial j b =>
    rw [monomial_scan,monomial_scan,
      show j+(2^a+v)=j+v+2^a*1 by omega,repeated]

theorem scan_zero (a v : ℕ) (P : ℤ[X]) :
    scan a v (modulus a*P)=0 := by
  rw [modulus,sub_mul,one_mul,map_sub,shift_scan,scan_repeat,sub_self]

theorem scan_reduce (a v : ℕ) (P : ℤ[X]) :
    scan a v P=scan a v (P %ₘ modulus a) := by
  conv_lhs => rw [← modByMonic_add_div P (modulus a)]
  rw [map_add,scan_zero,add_zero]

theorem scan_exact (a : ℕ) (P : ℤ[X]) :
    (∀ v, scan a v P=0) ↔ modulus a∣P := by
  have hm : (modulus a).Monic := monic_X_pow_sub_one (by positivity)
  refine ⟨?_,?_⟩
  · intro hv
    have hh : modulus a≠1 := fun h => not_isUnit_X_pow_sub_one ℤ _ (h.symm ▸ isUnit_one)
    have he := natDegree_modByMonic_lt P hm hh
    have hd : (modulus a).natDegree=2^a := by
      rw [modulus,← C_1,natDegree_X_pow_sub_C]
    rw [hd] at he
    let Q := P %ₘ modulus a
    have hz (v) : read a (fun i => ((Q.coeff i):ℚ)) v=0 := by
      have hx : scan a v Q=0 := (scan_reduce a v P).symm.trans (hv v)
      rw [Q.as_sum_range' _ he] at hx
      rw [map_sum] at hx
      simpa only [monomial_scan,read] using hx
    rw [← modByMonic_eq_zero_iff_dvd hm]
    change Q=0
    ext j
    rw [coeff_zero]
    by_cases hj : j<2^a
    · exact_mod_cast detect a (fun i => ((Q.coeff i):ℚ)) hz j hj
    exact coeff_eq_zero_of_natDegree_lt (he.trans_le (not_lt.mp hj))
  rintro ⟨Q,rfl⟩ v
  exact scan_zero a v Q

end Weight

end Dyadic
end
end KSFinal

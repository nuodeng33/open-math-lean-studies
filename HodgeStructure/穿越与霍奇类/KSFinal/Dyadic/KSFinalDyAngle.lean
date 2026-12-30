import KSFinalDyEnumeration

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter Weight

theorem signed_remainder (M x : ℤ) (hm : 0<M) (hx : ¬M∣x) :
    (-x)%M=M-x%M := by
  have h1 : 0<x%M := lt_of_le_of_ne (Int.emod_nonneg _ hm.ne')
    (Ne.symm fun h => hx (Int.dvd_iff_emod_eq_zero.mpr h))
  have h2 := Int.emod_lt_of_pos x hm
  have he : -x = M-x%M + M*(-(x/M)-1) := by
    have hh := Int.emod_add_mul_ediv x M
    linarith
  rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

theorem half_rem (a : ℕ) (v : ℤ) (hv : Odd v) :
    (v*entry a half)%2^(a+2)=2^(a+1) := by
  obtain ⟨p,rfl⟩ := hv
  have h : (0:ℤ)<2^(a+1) := by positivity
  rw [entry,pow_succ (2:ℤ) (a+1),mul_comm ((2:ℤ)^(a+1)) 2]
  exact rem p (by ring) h.le (by omega)

theorem five_odd (k : ℕ) : Odd ((5:ℤ)^k) := (show Odd (5:ℤ) from ⟨2,rfl⟩).pow

theorem angle_pos {e a : ℕ} (he : e≤a) (v j : ℕ) :
    ((2^(a+1) - (5^v*entry a (node false e j))%2^(a+2):ℤ):ℚ) =
      (2:ℚ)^(a-e)*w e (j+v) := by
  have hg (k : ℕ) : (2:ℤ)^(a+k)=2^(a-e)*2^(e+k) := by
    rw [← pow_add,show a-e+(e+k)=a+k by omega]
  have hh : (5:ℤ)^v*entry a (node false e j)=2^(a-e)*5^(j+v) := by
    simp only [entry,multiplier,Bool.false_eq_true,ite_false,one_mul,pow_add]
    ring
  rw [hh,hg 1,hg 2,Int.mul_emod_mul_of_pos _ _ (by positivity : (0:ℤ)<2^(a-e)),
    ← mul_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rfl

theorem angle {a : ℕ} (v : ℕ) (x : Letter) (h : live a x) :
    scan a v (chargeP a x)=
      ((2^(a+1) - (5^v*entry a x)%2^(a+2):ℤ):ℚ) := by
  cases x with
  | half => rw [chargeP,map_zero,half_rem a _ (five_odd _),sub_self,Int.cast_zero]
  | node b e j =>
    have hu : scan a v (X^j*norm a e) =
        ((2^(a+1) - (5^v*entry a (node false e j))%2^(a+2):ℤ):ℚ) := by
      rw [mul_comm,scan_layer h.1,angle_pos h.1]
      have hr := monomial_scan e v j 1
      rw [← C_mul_X_pow_eq_monomial,C_1,one_mul,Int.cast_one,mul_one] at hr
      rw [hr]
    cases b with
    | false => exact hu
    | true =>
      have he : entry a (node true e j)= -entry a (node false e j) := by simp [entry,multiplier]
      rw [chargeP,ite_eq_left rfl,map_neg,hu,he,mul_neg,
        signed_remainder _ _ (by positivity) (entry_not_zero _ (five_odd _) _)]
      rw [pow_succ (2:ℤ) (a+1),← Int.cast_neg]
      congr 1
      ring

end Fermat

end Dyadic
end
end KSFinal

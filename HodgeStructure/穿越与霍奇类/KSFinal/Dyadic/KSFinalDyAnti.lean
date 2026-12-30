import KSFinalDyRadix
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Weight


def wave (h : ℕ) (w : ℕ→ℚ) : ℚ[X] :=
  ∑ j∈Finset.range h, C (w j) * X^j

theorem wave_lt {h : ℕ} (hh : 0<h) (w : ℕ→ℚ) :
    (wave h w).natDegree < h := by
  have he : (wave h w).natDegree≤h-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply le_trans (natDegree_mul_le)
    rw [natDegree_C,natDegree_X_pow,zero_add]
    have := Finset.mem_range.mp hi
    omega
  omega

theorem wave_ne {h : ℕ} (hh : 0<h) {w : ℕ→ℚ} (hw : w 0≠0) : wave h w≠0 := by
  have he : (wave h w).coeff 0=w 0 := by
    rw [wave,finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hh)]
    · simp
    intro j _ hj
    simp [coeff_X_pow,Ne.symm hj]
  intro hz
  rw [hz,coeff_zero] at he
  exact hw he.symm

theorem irred (a : ℕ) : Irreducible ((X:ℚ[X])^(2^a)+1) := by
  have hh := cyclotomic.irreducible_rat
    (show 0<(2:ℕ)^(a+1) by positivity)
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two,Finset.sum_range_succ] at hh
  simpa [add_comm] using hh

theorem coprime (a : ℕ) {w : ℕ→ℚ} (hw : w 0≠0) :
    IsCoprime ((X:ℚ[X])^(2^a)+1) (wave (2^a) w) := by
  rw [Irreducible.coprime_iff_not_dvd (irred a)]
  intro h
  have hp : 0<(2:ℕ)^a := by positivity
  have he := natDegree_le_of_dvd h (wave_ne hp hw)
  have hd := natDegree_X_pow_add_C (R:=ℚ) (n:=2^a) (r:=1)
  rw [C_1] at hd
  rw [hd] at he
  exact Nat.not_le_of_lt (wave_lt hp w) he

variable {M : Type} [AddCommGroup M] [Module ℚ M] (T : Module.End ℚ M)

theorem eval_wave (h : ℕ) (w : ℕ→ℚ) (x : M) :
    aeval T (wave h w) x = ∑ j∈Finset.range h, w j • ((T^j) x) := by
  simp only [wave,map_sum,map_mul,map_pow,aeval_C,aeval_X,LinearMap.sum_apply,
    mul_apply_eq_comp,Module.algebraMap_end_apply]

theorem anti (a : ℕ) (x : M) (hx : (T^(2^a)) x= -x)
    (w : ℕ→ℚ) (hw : w 0≠0) (hs : ∑ j∈Finset.range (2^a), w j • ((T^j) x)=0) :
    x=0 := by
  obtain ⟨p,q,he⟩ := coprime a hw
  have h := congrArg (fun P : ℚ[X] => aeval T P x) he
  simp only [map_add,map_mul,map_pow,map_one,aeval_X,LinearMap.add_apply,
    mul_apply_eq_comp,one_apply_eq_self,hx,neg_add_cancel,eval_wave,hs,map_zero,zero_add] at h
  exact h.symm

end Weight

end Dyadic
end
end KSFinal

import SlopeRegular

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn

theorem integral (g : OrderFn K) {f : K⟦X⟧} (hf : g.Root f) :
    IsIntegral g.regular f := by
  obtain ⟨m,A,hm,ha,he⟩ := hf
  let B : ℕ → g.regular := fun i => if h : i < m then ⟨A i,(ha i h).1⟩ else 0
  let p : Polynomial g.regular := ∑ i ∈ range m, Polynomial.C (B i) * Polynomial.X ^ i
  have hd : p.natDegree ≤ m-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := mem_range.mp hi
    omega
  have hb : p.degree < m := by
    have h : p.natDegree < (Polynomial.X^m : Polynomial g.regular).natDegree := by
      rw [Polynomial.natDegree_X_pow]; omega
    simpa using Polynomial.degree_lt_degree h
  refine ⟨_,Polynomial.monic_X_pow_sub hb,?_⟩
  change Polynomial.aeval f (Polynomial.X^m - p) = 0
  unfold p
  rw [map_sub,map_pow,Polynomial.aeval_X,sub_eq_zero,map_sum,he]
  exact sum_congr rfl fun i hi => by
    rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    have hB : (algebraMap g.regular K⟦X⟧) (B i) = A i := by
      unfold B
      rw [dite_eq_left (mem_range.mp hi)]
      rfl
    rw [hB]

end OrderFn

open Polynomial

section Subring

variable {B : Type*} [CommRing B] [IsDomain B] (R : Subring B) (y : B)

omit [IsDomain B] in
theorem evaluated (p : Polynomial R) : aeval y p ∈ Algebra.adjoin R {y} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p,rfl⟩

theorem separable_equation [CharZero B] (hi : IsIntegral R y) :
    ∃ p : Polynomial R, aeval y p = 0 ∧ aeval y p.derivative ≠ 0 := by
  have he : ∃ n, ∃ p : Polynomial R, p ≠ 0 ∧ aeval y p = 0 ∧ p.natDegree = n := by
    obtain ⟨p,hp,h⟩ := hi
    exact ⟨_,p,hp.ne_zero,h,rfl⟩
  obtain ⟨p,hp,ha,hg⟩ := Nat.find_spec he
  have hn : p.natDegree ≠ 0 := by
    intro hz
    have h := eq_C_of_natDegree_eq_zero hz
    rw [h,aeval_C] at ha
    have hc : p.coeff 0 = 0 := Subtype.ext ha
    rw [hc,map_zero] at h
    exact hp h
  refine ⟨p,ha,fun hu => ?_⟩
  have hh := Nat.find_min' he ⟨p.derivative,derivative_ne_zero.mpr hn,hu,rfl⟩
  exact (natDegree_derivative_lt hn).not_ge (hg.trans_le hh)

end Subring

end PoleSequence
end

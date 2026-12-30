import CrestPair

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] {p q n : ℕ}

theorem geometric {I : Ideal R} (hp : (p : R) ∈ I) {t : R} (ht : t - 1 ∈ I) :
    (∑ j ∈ range p, t^j) ∈ I := by
  have h := Ideal.Quotient.eq.mpr ht
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_sum]
  simp only [map_pow,h,map_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hp)

theorem deepen {I : Ideal R} (hp : (p : R) ∈ I) {t : R} (ht : t - 1 ∈ I) (n : ℕ) :
    t^(p^n) - 1 ∈ I^(n+1) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    have hu : t^(p^n)-1 ∈ I := Ideal.mem_of_dvd I
      (sub_one_dvd_pow_sub_one _ _) ht
    have ha := Ideal.mul_mem_mul (geometric hp hu) ih
    rw [geom_sum_mul,← pow_mul,←pow_succ,←pow_succ'] at ha
    exact ha

def stair (p q : ℕ) := pair (p : ℤ[X]) (X^q+1)

theorem sign_depth (hp : Odd p) (n q : ℕ) :
    law (q * p^n) ≤ stair p q ^ (n+1) := by
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  have he : -(X^q:ℤ[X])-1 ∈ stair p q := by
    rw [←neg_add']
    exact (Ideal.neg_mem_iff _).mpr (second _ _)
  have ht := deepen (p := p) (first _ _) he n
  rw [(hp.pow).neg_pow,←neg_add',← pow_mul] at ht
  exact (Ideal.neg_mem_iff _).mp ht

end
end LocalArity

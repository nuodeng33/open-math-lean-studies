import HermiteUnique

open Polynomial

namespace AffineLift

noncomputable section

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

def numerator (p : ℤ[X]) (z b : R) : R :=
  ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • (z^(p.natDegree-i) * b^i)

/-- Actual clearing of a common denominator without assuming commutativity of matrices. -/
theorem clear (p : ℤ[X]) (ι : R →+* S) {z b : R} {a : S}
    (h : ι b = ι z * a) (hc : Commute (ι z) a) :
    ι (numerator p z b) = (ι z)^p.natDegree * aeval a p := by
  rw [numerator, map_sum, aeval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_zsmul, map_mul, map_pow, map_pow, h, hc.mul_pow, ← mul_assoc, pow_sub_mul_pow _ hi']
  exact (mul_smul_comm _ _ _).symm

theorem boundary (p : ℤ[X]) (π : R →+* T) {z : R} (hz : π z = 0) (b : R) :
    π (numerator p z b) = p.leadingCoeff • (π b)^p.natDegree := by
  rw [numerator, map_sum, Finset.sum_range_succ]
  have h₀ (i : ℕ) (hi : i ∈ Finset.range p.natDegree) :
      π (p.coeff i • (z^(p.natDegree-i)*b^i)) = 0 := by
    have hl := Finset.mem_range.mp hi
    rw [map_zsmul, map_mul, map_pow, hz, zero_pow (by omega), zero_mul, smul_zero]
  rw [Finset.sum_eq_zero h₀, zero_add, map_zsmul, Nat.sub_self, pow_zero, one_mul, map_pow,
    coeff_natDegree]

/-- If a boundary quotient sees a nonzero numerator, there is no smaller pole. -/
theorem cannot_decrease (ι : R →+* S) (hinj : Function.Injective ι) (π : R →+* T)
    {u b : R} {p : S} {n : ℕ} (hu : π u = 0) (hn : π b ≠ 0)
    (hb : ι b = ι u ^ n * p) {j : ℕ} (hj : j < n) :
    ¬ ∃ c : R, ι c = ι u ^ j * p := by
  rintro ⟨c,hc⟩
  have e : b = u^(n-j)*c := by
    apply hinj
    rw [hb, map_mul, map_pow, hc, ← mul_assoc, pow_sub_mul_pow _ hj.le]
  apply hn
  rw [e, map_mul, map_pow, hu, zero_pow (by omega), zero_mul]

theorem tip {B t C : T} {q : ℕ} (hsq : B^2 = t*C) (ht : Commute t C) (htB : Commute t B)
    (hy : t^q * B ≠ 0)
    (hc : ∀ X : T, C*(t^q*B*X) = 0 → t^q*B*X = 0) :
    B^(2*q+1) ≠ 0 := by
  cases q with
  | zero => simpa using hy
  | succ q =>
    have he : Commute C (t^(q+1)*B) := by
      show C * (t^(q+1)*B) = t^(q+1)*B*C
      rw [← mul_assoc, (ht.pow_left _).symm.eq, pow_succ, mul_assoc _ t C, ← hsq,
        mul_assoc, mul_assoc _ t B, mul_assoc, htB.eq, mul_assoc B t C, ← hsq]
      simp [pow_two,mul_assoc]
    have hy' (n : ℕ) : C^n * (t^(q+1)*B) ≠ 0 := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', mul_assoc, (he.pow_left n).eq]
        intro hn
        exact ih (((he.pow_left n).eq).trans (hc (C^n) hn))
    rw [pow_succ, pow_mul, hsq, ht.mul_pow, (ht.pow_pow _ _).eq, mul_assoc]
    exact hy' _

/-- Exact pole of every commuting correction.  The hypotheses at the chosen
    boundary point are expressed solely in the ring of the truncated fibre. -/
theorem exact_pole [Module.IsTorsionFree ℤ T]
    (ι : R →+* S) (hinj : Function.Injective ι) (π : R →+* T)
    {u b : R} {a p : S} {q D : ℕ} {t C : T}
    (hu : π u = 0) (hd : 0 < D)
    (hb : ι b = ι (u^D) * a) (hc : Commute (ι (u^D)) a)
    (hdef : (a*(a-1))^(q+1) = 0)
    (hp : Commute a p) (he : IsIdempotentElem p) (hn : IsNilpotent (a-p))
    (hsq : (π b)^2 = t*C) (ht : Commute t C) (htB : Commute t (π b))
    (hy : t^q * π b ≠ 0)
    (hi : ∀ X : T, C*(t^q * π b*X) = 0 → t^q * π b*X = 0) :
    (∃ c : R, ι c = ι u ^ ((2*q+1)*D) * p) ∧
    ∀ j < (2*q+1)*D, ¬∃ c : R, ι c = ι u ^ j * p := by
  have ha := unique_correction hdef hp he hn
  have eh := clear (hermite q) ι hb hc
  rw [hermite_degree, map_pow, ← pow_mul, Nat.mul_comm D, ← ha] at eh
  refine ⟨⟨_,eh⟩, fun _ hj => cannot_decrease ι hinj π hu ?_ eh hj⟩
  have hz : π (u^D) = 0 := by rw [map_pow,hu,zero_pow hd.ne']
  rw [boundary _ π hz,hermite_degree]
  apply smul_ne_zero _ (tip hsq ht htB hy hi)
  apply leadingCoeff_ne_zero.mpr
  intro e
  have h := (hermite_jets q).values.2
  rw [e,eval_zero] at h
  exact zero_ne_one h

end
end AffineLift

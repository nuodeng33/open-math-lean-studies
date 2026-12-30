import PeriodAdjust
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}

def pairing (Q : Form V) (p a j : ℕ) (q z k : ℤ) (u : V) (i : ℕ) : Prop :=
  (p:ℤ)^i ∣ 2*q*z-(p:ℤ)^a*k ∧
  (∀ v, (p:ℤ)^i ∣ (p:ℤ)^j*Q.pair u v) ∧
  (p:ℤ)^i ∣ (p:ℤ)^a*z

omit hp in
theorem pair_from {l : ℕ} (h : marks p a j q z k l) :
    pairing Q p a j q z k u l :=
  ⟨h.1,fun w => dvd_mul_of_dvd_left h.2.1 (Q.pair u w),h.2.2⟩

theorem lower (h : nullRow p a j q z (Q.norm u) k) :
    pairing Q p a j q z k u (cost p a j q) :=
  pair_from (any_marks h)

theorem upper {i : ℕ} (hu : (p:ℤ) ∣ Q.pair u v-1)
    (h : pairing Q p a j q z k u i) : marks p a j q z k i := by
  have eu := unit_pair hu
  have ec : IsCoprime (p:ℤ) (Q.pair u v) :=
    (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr eu
  exact ⟨h.1,(ec.pow_left (m:=i)).dvd_of_dvd_mul_right (h.2.1 v),h.2.2⟩

end Period

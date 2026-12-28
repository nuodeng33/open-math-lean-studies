import TurnBlock

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

/-- Sum of the roots on the nonzero side of the central splitting. -/
def traceSeries (m : ℕ) (x : Profile r) : Series :=
  ∑ i : Fin r, root m (freq i) (x.val i)

/-- A candidate cost c must clear *all* coefficients.
Substitution t=u*s multiplies the j-th coefficient by u^j. -/
def Fits (m : ℕ) (x : Profile r) (q c : ℕ) : Prop :=
  ∀ j ≤ q, U^j ∣ U^c * coeff j (traceSeries m x)

def coordSum (m : ℕ) (x : Profile r) (n : ℕ) : Coef :=
  ∑ i : Fin r, coeff n (V m (freq i) (x.val i))

theorem residue (m : ℕ) (x : Profile r) (n : ℕ) :
    U^(m-1) ∣ coordSum m x n - const (signal x n) := by
  unfold coordSum const signal
  rw [map_sum,← Finset.sum_sub_distrib]
  exact dvd_sum fun i _ => tail m (freq i) (x.val i) n

theorem low (x : Profile r) (h : j < m+1) :
    U^j ∣ coeff j (traceSeries m x) := by
  unfold traceSeries
  rw [map_sum]
  apply dvd_sum
  intro i _
  rcases j with _|j
  · simp
  unfold root lift u
  simp only [map_add,map_sub,coeff_C,coeff_C_mul,coeff_X_pow_mul',coeff_X,
    ite_eq_right (Nat.not_le.mpr h),ite_eq_right (Nat.succ_ne_zero _),mul_zero,add_zero,
    zero_sub]
  by_cases hj : j = 0
  · subst j
    rw [Nat.zero_add,pow_one,dvd_neg]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  simp [hj]

theorem high (x : Profile r) (hm : 1 ≤ m) (n : ℕ) :
    coeff (n+(m+1)) (traceSeries m x) = U^m*coordSum m x n := by
  unfold traceSeries coordSum
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold root lift u
  simp only [map_add,map_sub,coeff_C,coeff_C_mul,coeff_X_pow_mul,coeff_X,
    ite_eq_right (show n+(m+1) ≠ 0 by omega),ite_eq_right (show n+(m+1) ≠ 1 by omega),
    mul_zero,sub_zero,zero_add]

end SpectralMenu
end

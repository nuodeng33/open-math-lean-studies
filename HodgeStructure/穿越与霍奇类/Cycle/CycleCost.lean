import CycleBase

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

/-- Test all selected determinant roots at truncation m+r+n.
The variable t is u*s as in TurnBlock. -/
def Pay (F : Modes r) (m : ℕ) (x : Profile r) (n c : ℕ) : Prop :=
  ∃ y : Fin r → Series,
    (∀ i, constantCoeff (y i) = U ∧ eqn m (F.a i) (x.val i) (y i) = 0) ∧
      ∀ k ≤ m+r+n, U^k ∣ U^c * coeff k (∑ i, y i)

def Best (F : Modes r) (m : ℕ) (x : Profile r) (n : ℕ) : Prop :=
  ∀ (y : Profile r) (c : ℕ), Pay F m y n c → Pay F m x n c

def series (F : Modes r) (m : ℕ) (x : Profile r) : Series :=
  ∑ i : Fin r, root m (F.a i) (x.val i)

def row (F : Modes r) (m : ℕ) (x : Profile r) (n : ℕ) : Coef :=
  ∑ i : Fin r, coeff n (V m (F.a i) (x.val i))

theorem weights (F : Modes r) (m : ℕ) (x : Profile r) (k : ℕ) :
    U^(m-1) ∣ row F m x k - const (read F x k) := by
  unfold row const read
  rw [map_sum,← Finset.sum_sub_distrib]
  exact dvd_sum fun i _ => tail m _ _ _

theorem realized (F : Modes r) (hm : 2 ≤ m) (x : Profile r) (n c : ℕ) :
    Pay F m x n c ↔ ∀ k ≤ m+r+n, U^k ∣ U^c * coeff k (series F m x) := by
  constructor
  · rintro ⟨y,hy,h⟩
    have he : y = fun i => root m (F.a i) (x.val i) :=
      funext fun i => Block.unique m _ _ (by omega) (hy i).1 (hy i).2
    rw [he] at h
    exact h
  exact fun h => ⟨_,fun _ => ⟨centered _ _ _,root_eq _ _ _ (by omega)⟩,h⟩

theorem initial (F : Modes r) (x : Profile r) (h : j < m+1) :
    U^j ∣ coeff j (series F m x) := by
  unfold series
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

theorem shifted (F : Modes r) (x : Profile r) (hm : 1 ≤ m) (n : ℕ) :
    coeff (n+(m+1)) (series F m x) = U^m*row F m x n := by
  unfold series row
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold root lift u
  simp only [map_add,map_sub,coeff_C,coeff_C_mul,coeff_X_pow_mul,coeff_X,
    ite_eq_right (show n+(m+1) ≠ 0 by omega),ite_eq_right (show n+(m+1) ≠ 1 by omega),
    mul_zero,sub_zero,zero_add]

end Renewal
end SpectralMenu
end

import PairsBridge

noncomputable section
namespace RootBudget
open Polynomial Finset
variable {L d n m k r : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : Polynomial ℂ} {p q u v : ℕ → Polynomial ℂ}

abbrev Coef (L d : ℕ) := Fin L → Fin (d+1) → ℂ

def enc (y : Coef L d) (i : ℕ) : ℂ[X] :=
  if hi : i < L then
    ∑ j : Fin (d+1), C (y ⟨i,hi⟩ j) * X^(j:ℕ)
  else 0

theorem encCoeff (y : Coef L d) (i t : ℕ) (hi : i < L) :
    (enc y i).coeff t =
        if ht : t < d+1 then y ⟨i,hi⟩ ⟨t,ht⟩ else 0 := by
  rw [enc,dite_eq_left hi,finsetSum_coeff]
  by_cases ht : t < d+1
  · rw [dite_eq_left ht,sum_eq_single ⟨t,ht⟩]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro a _ ha
      rw [coeff_C_mul_X_pow,ite_eq_right]
      intro he
      exact ha (Fin.ext he.symm)
    · simp
  · rw [dite_eq_right ht]
    apply sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

def represent (n L d : ℕ) (p : ℕ → ℂ[X]) : Coef L d :=
  fun i j => if i.val < n then (p i.val).coeff j.val else 0

theorem enc_repr (hp : Cap n m p) (hn : n ≤ L) (hm : m ≤ d)
    (i : ℕ) (hi : i < n) :
    enc (represent n L d p) i = p i := by
  ext t
  rw [encCoeff _ _ _ (hi.trans_le hn)]
  split
  · simp [represent,hi]
  · exact (coeff_eq_zero_of_natDegree_lt ((hp i hi).trans_lt (by omega))).symm

theorem encZero : enc (0 : Coef L d) = 0 := by
  funext i
  by_cases hi : i < L <;> simp [enc,hi]

theorem encAdd (y z : Coef L d) : enc (y+z) = enc y + enc z := by
  funext i
  by_cases hi : i < L <;> simp [enc,hi,add_mul,sum_add_distrib]

theorem encMul (c : ℂ) (y : Coef L d) : enc (c • y) = c • enc y := by
  funext i
  by_cases hi : i < L
  · simp [enc,hi,smul_eq_mul,smul_sum,←C_mul',mul_assoc]
  · simp [enc,hi]


end RootBudget

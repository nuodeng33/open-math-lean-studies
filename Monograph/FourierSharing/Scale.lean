module

public import FourierSharing.Exponents

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}
variable {l : ι → ℕ} {h : ι → ℝ} {q : ℕ}
variable {K t T : ℝ} {L : ι → ℝ}

def repeatCount (K : ℝ) (L : ι → ℝ) (P : ι → Finset ℕ) (i : ι) :=
  copies K (P i).card (L i)

def allowance (L : ι → ℝ) (i : ι) := 2^71*L i*Real.logb 2 (L i)

structure Scale (U : Finset ι) (P : ι → Finset ℕ) (L : ι → ℝ) (K t : ℝ) : Prop where
  time : 4 ≤ t
  positive : 0 < K
  total : t*K/2 ≤ (allP U P).card
  level : ∀ i ∈ U, 2 ≤ L i
  width : ∀ i ∈ U, ((P i).card:ℝ) ≤ 2*L i*K

theorem Scale.fit [DecidableEq ι] (a : Scale U P L K t)
    (large : ∀ i ∈ U, allowance L i ≤ h i) (j : ι) :
    ∀ i ∈ U, 16*count t*portions U P i+(2*repeatCount K L P i:ℕ)+
      (if i=j then 2 else 0) ≤ h i := by
  intro i hi
  apply le_trans _ (large _ hi)
  have bound := sufficient a.time a.positive (a.level _ hi)
    (Nat.cast_nonneg (α := ℝ) _) a.total (a.width _ hi)
  exact (add_le_add_right (show (if i=j then (2:ℝ) else 0) ≤ 2 by split <;>norm_num) _).trans bound

lemma error (ht : 4 ≤ t) (limit : T ≤ 2*t)
    (ratio : (allP U P).card ≤ 12*(P j).card) (live : (allP U P).Nonempty) :
    (1/2:ℝ)^(count t)/(P j).card ≤ 12*(t/(allP U P).card)*(2:ℝ)^(-T) := by
  have power : (1/2:ℝ)^(count t) ≤ (2:ℝ)^(-T) := by
    rw [one_div,inv_pow,Real.rpow_neg (by norm_num),←one_div,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [limit,ht,(count_bounds ht).1])
  have many := card_pos.mpr live
  have enough : 0 < (P j).card := by omega
  have le : ((allP U P).card:ℝ) ≤ 12*(P j).card := by exact_mod_cast ratio
  have one : 1 / ((P j).card:ℝ) ≤ 12*(t/(allP U P).card) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [le,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (P j).card),
      Nat.cast_nonneg (α := ℝ) (P j).card]
  rw [div_eq_inv_mul,←one_div]
  have tp : 0 ≤ t := by linarith only [ht]
  exact mul_le_mul one power (by positivity) (by positivity)

end
end MultiplicationBudget.FourierSharing

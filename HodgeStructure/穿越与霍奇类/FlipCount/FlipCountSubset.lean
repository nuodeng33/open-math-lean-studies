import FlipCountRange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

namespace FlipCount
open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

noncomputable def sg (t : Finset ι) (i : ι) : ℤ := if i ∈ t then -1 else 1
noncomputable def gen (s t : Finset ι) : ℤ[X] := ∏ i ∈ s, (1+C (sg t i)*X)

theorem sg_prod (u t : Finset ι) : (∏ i ∈ u, sg t i) = (-1:ℤ)^(u ∩ t).card := by
  simp only [sg,prod_ite,filter_mem_eq_inter,prod_const,one_pow,mul_one]

theorem signed_term (u t : Finset ι) (j : ℕ) :
    (∏ i ∈ u, C (sg t i)*X).coeff j =
      if u.card = j then (-1:ℤ)^(u ∩ t).card else 0 := by
  rw [prod_mul_distrib,← map_prod,sg_prod,prod_const,coeff_C_mul_X_pow]
  simp [eq_comm]

end FlipCount

module

public import RA18.ExcessOrth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The two parts of each label have squared energies equal to its weight and the complementary weight. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

theorem prod (S : T) (i : ι) : P.F S i * P.C S i = w i * P.F S i ^ 2 := by
  by_cases hi : i ∈ S.val
  · rw [P.inside S i hi]; ring
  simp [P.support S i hi]

theorem mass_c (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (i : ι) : ∑ S, P.C S i ^ 2 = w i := by
  have hh := congrFun (P.orth_rows hm hc hn (Pi.single i 1)) i
  rw [mulVec_single_one,Pi.zero_apply] at hh
  change ∑ S, P.C S i * (P.F S i - P.C S i) = 0 at hh
  have h₀ : (∑ S, P.F S i * P.C S i) = w i := by
    simp_rw [P.prod]
    rw [← mul_sum,hn i,mul_one]
  simp only [mul_sub,sum_sub_distrib,mul_comm (P.C _ i) (P.F _ i)] at hh
  simp only [pow_two]
  linarith only [hh,h₀]

theorem mass_b (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (i : ι) : ∑ S, P.B S i ^ 2 = 1-w i := by
  have he (S) : P.B S i ^ 2 = P.F S i ^ 2 - 2 * (P.F S i * P.C S i) +
      P.C S i ^ 2 := by
    change (P.F S i - P.C S i)^2 = _
    ring
  simp_rw [he,P.prod]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hn i,P.mass_c hm hc hn]
  ring

end Chart

end RA18.Weight.Excess

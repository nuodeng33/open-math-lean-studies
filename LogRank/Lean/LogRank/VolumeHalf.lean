module

public import LogRank.VolumeTrace
public import LogRank.ShrinkCovariance

/-! Discard at most half the labels when replacing an average squared length by a maximum length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Nonempty X] {C : ℝ}

theorem half {z : X → ℝ} (hz : ∀ i, 0 ≤ z i) (hp : 0 < C) (hc : ∑ i, z i ≤ C) :
    ∃ S : Finset X, Fintype.card X ≤ 2*S.card ∧ ∀ i ∈ S, z i ≤ 2*C/Fintype.card X := by
  let T := univ.filter fun i => 2*C < Fintype.card X*z i
  have hh : (T.card:ℝ)*(2*C) ≤ Fintype.card X*C := calc
    _ = ∑ _ ∈ T, 2*C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, Fintype.card X*z i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hz i)).trans hc)
          (Nat.cast_nonneg _)
  have hq : 2*T.card ≤ Fintype.card X := by
    have hs : 2*(T.card:ℝ) ≤ Fintype.card X := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [hh]
    exact_mod_cast hs
  refine ⟨Tᶜ,by rw [card_compl];omega,?_⟩
  intro i hi
  have he := mem_compl.mp hi
  have hn : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hn,mul_comm]
  exact le_of_not_gt fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)

end LogRank.Volume

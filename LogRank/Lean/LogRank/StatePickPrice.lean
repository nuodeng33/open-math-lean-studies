module

public import LogRank.StatePickView

/-! The initial entropy budget depends only on rank and trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M N L : Matrix X X ℝ}
namespace View
variable (V : View M) (W : View N)

theorem lower (hh : M.trace ≤ 1) (hr : M.rank ≤ 2^h) :
    -(1+(h:ℝ)) ≤ V.val := by
  let T := univ.filter fun i => V.d i ≠ 0
  have ht : T.card ≤ 2^h := by
    simpa [T,Fintype.card_subtype] using V.atoms.trans hr
  have he : (∑ i ∈ T, V.d i) = M.trace := by
    rw [← V.sum_d]
    apply sum_subset (filter_subset _ _)
    intro i hi hi'
    by_contra hc
    exact hi' (mem_filter.mpr ⟨hi,hc⟩)
  have hv : (∑ i ∈ T, V.d i * log (V.d i)) = V.val := by
    apply sum_subset (filter_subset _ _)
    intro i hi hi'
    have hx : V.d i = 0 := by
      by_contra hc
      exact hi' (mem_filter.mpr ⟨hi,hc⟩)
    rw [hx,zero_mul]
  have hp : 0 < (2:ℝ)^h := by positivity
  have h₀ := sum_le_sum (s := T) fun i _ => scale_log (V.nn i) (inv_pos.mpr hp)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_sub_distrib,← Finset.sum_mul,
    hv,he,Real.log_inv,Real.log_pow] at h₀
  have h₁ : (T.card:ℝ)*((2:ℝ)^h)⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast ht)
  have h₂ : M.trace*(h*log 2) ≤ (h:ℝ) :=
    (mul_le_of_le_one_left (by positivity) hh).trans (mul_le_of_le_one_right
      (by positivity) (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) |>.trans (by norm_num)))
  linarith only [h₀,h₁,h₂,show 0 ≤ M.trace by
    rw [← V.sum_d]; exact sum_nonneg fun i _ => V.nn i]

end View

end LogRank.StatePick

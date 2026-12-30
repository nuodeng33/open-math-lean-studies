module

public import LogRank.TileCaptureCore
public import LogRank.TileBasis

/-! Truncation of a finite list by a bound on its mean squared length.
We charge the discarded fraction in natural logarithms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Real
open scoped Classical

variable {X E : Type} [Fintype X] [Nonempty X] [NormedAddCommGroup E]

private theorem width_fraction {N b q : ℝ} (hn : 0 < N) (hq : 0 ≤ q) (hu : q ≤ 1/2)
    (hb : N-b ≤ q*N) :
    0 < b ∧ log N - log b ≤ 2*q := by
  have h : N ≤ 2*b := by linarith only [hb,mul_le_mul_of_nonneg_right hu hn.le]
  have hp : 0 < b := by linarith only [h,hn]
  refine ⟨hp,?_⟩
  rw [← log_div hn.ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos hn hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [hb,mul_le_mul_of_nonneg_left h hq]

theorem width_trim (v : X → E) {t q : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (hu : q ≤ 1/2)
    (hv : ∑ i, ‖v i‖^2 ≤ t*q*(Fintype.card X:ℝ)) :
    ∃ B : Finset X, B.Nonempty ∧ (∀ i ∈ B, ‖v i‖^2 ≤ t) ∧
      log (Fintype.card X:ℝ) - log (B.card:ℝ) ≤ 2*q := by
  let B := univ.filter fun i => ‖v i‖^2 ≤ t
  have h : ((Bᶜ.card:ℝ) * t) ≤ t*q*(Fintype.card X:ℝ) := by
    calc
      _ = ∑ _i ∈ Bᶜ, t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bᶜ, ‖v i‖^2 := by
        apply sum_le_sum
        intro i hi
        exact (lt_of_not_ge fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)).le
      _ ≤ ∑ i, ‖v i‖^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hv
  have hc : (Bᶜ.card:ℝ) + B.card = Fintype.card X := by
    exact_mod_cast card_compl_add_card B
  have hb : (Fintype.card X:ℝ) - B.card ≤ q*Fintype.card X := by
    rw [← eq_sub_iff_add_eq.mpr hc]
    apply le_of_mul_le_mul_left _ ht
    rw [mul_comm t,← mul_assoc t]
    exact h
  have hn : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hp,hr⟩ := width_fraction hn hq hu hb
  exact ⟨B,card_pos.mp (Nat.cast_pos.mp hp),fun _ hi => (mem_filter.mp hi).2,hr⟩

end LogRank.Tile

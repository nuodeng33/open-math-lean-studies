module

public import LogRank.AimTail

/-! Small joint mean gives small section means on at least half the right labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U V : Finset Y}
    {v : Y → H → ℝ} {w : Y → L → ℝ}
    {B : Y → Matrix H L ℝ} {c : Y → Z → ℝ}

theorem halve (hu : U.Nonempty) {f : Y → ℝ} (hn : ∀ i ∈ U, 0 ≤ f i)
    {δ : ℝ} (hp : 0 < δ) (hf : avg U f ≤ δ/2) :
    ∃ V ⊆ U, U.card ≤ 2*V.card ∧ ∀ i ∈ V, f i ≤ δ := by
  let V := U.filter fun i => f i ≤ δ
  let W := U.filter fun i => ¬ f i ≤ δ
  have hW : W ⊆ U := filter_subset _ _
  have he : V.card + W.card = U.card := card_filter_add_card_filter_not _
  have hD : (W.card:ℝ) * δ ≤ (U.card:ℝ) * (δ/2) := by
    calc
      _ = ∑ _ ∈ W, δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ W, f i := sum_le_sum fun _ hi => (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ U, f i := sum_le_sum_of_subset_of_nonneg hW (fun i hi _ => hn i hi)
      _ = _ := (avg_times hu f).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (card_real hu).le
  have hD' : 2 * (W.card:ℝ) ≤ U.card := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hD]
  have : 2*W.card ≤ U.card := by exact_mod_cast hD'
  exact ⟨V,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩

theorem list_rank_dim (v : Y → H → ℝ) : listRank v ≤ Fintype.card H := by
  simpa only [Matrix.one_mulVec] using listRank_generated (1 : Matrix H H ℝ) v

theorem mass_output (hQ : Contractive Q) : Angle.mass Q ≤ Fintype.card Z := by
  have hm := adv_mass_right hQ (1 : Matrix Z Z ℝ)
  rw [Matrix.one_mul] at hm
  simpa [Angle.mass] using hm

end LogRank.Pulse

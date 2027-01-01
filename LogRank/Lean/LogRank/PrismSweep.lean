module

public import LogRank.PrismSweepPrepare

/-! One preparation simultaneously controls the full operator and its product with a prescribed list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

theorem mem_both {i : Y} :
    i ∈ both U A R S K d t ↔ i ∈ U ∧ opLE (A i * Sᵀ) ((t^d:ℕ):ℝ)⁻¹ ∧
      opLE ((R i)ᵀ * (A i * Sᵀ)) (2/(K:ℝ)^1200) :=
  mem_filter

theorem scale_eq (d t : ℕ) : scale d t = 4 * (t:ℝ)^(2*d+15) := by
  rw [scale,MatchScale.cutScale,← mul_assoc]
  norm_num

theorem width_eq (r d t : ℕ) : width r d t = 8 * (r+1) * t^(4*d+30) := by
  rw [width,MatchScale.cutWidth,← mul_assoc,← mul_assoc,show (4:ℕ)*2=8 by decide]

theorem crossed_contraction_cut (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (h : Room K e q r d p t) (hx : ∀ U : Finset Y, PrismLift.Excluded K e U)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r) :
    ∃ U ⊆ T, ∃ P : Matrix H (Fin (width r d t)) ℝ, U.Nonempty ∧ Angle.mass P ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ fee K d t * log (2*(r:ℝ)+1) ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d t)^2)⁻¹) →
      U.card ≤ 4 * (both U A R S K d t).card := by
  obtain ⟨U,hs,C,hu,hC,hc,hprep⟩ := prepare A R h hx hT hA hR har hrr
  obtain ⟨P,hP,he⟩ := cut r d h.scale.pos hC
  exact ⟨U,hs,P,hu,hP,hc,hprep _ P he⟩

/-- Both predicates hold on the same quarter of labels, chosen after the test.
The population and the supported probe are common to all subsequent tests. -/
theorem crossed_contraction_supported (A : Y → Matrix H I ℝ) (R : Y → Matrix H J ℝ)
    (h : Room K e q r d p t) (hx : ∀ U : Finset Y, PrismLift.Excluded K e U)
    (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1) (hR : ∀ i, Angle.mass (R i) ≤ 1)
    (har : listRank (fun i => flat (A i)) ≤ r) (hrr : listRank (fun i => flat (R i)) ≤ r) :
    ∃ U ⊆ T, ∃ P : Matrix H H ℝ, U.Nonempty ∧ Angle.mass P ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (width r d t) → P i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ fee K d t * log (2*(r:ℝ)+1) ∧
      ∀ (L Z : Type) [Fintype L] [Fintype Z],
      ∀ (Q : Matrix Z (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → Z → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d t)^2)⁻¹) →
      U.card ≤ 4 * (both U A R S K d t).card := by
  obtain ⟨U,hs,C,hu,hC,hc,hprep⟩ := prepare A R h hx hT hA hR har hrr
  obtain ⟨P,hP,hzero,he⟩ := supported r d h.scale.pos hC
  exact ⟨U,hs,P,hu,hP,hzero,hc,hprep _ P he⟩

end LogRank.PrismSweep

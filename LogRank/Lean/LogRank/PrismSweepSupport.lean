module

public import LogRank.PrismSweepBase

/-! Truncating the common probe preserves both measurement bounds after projecting the output. -/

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

def Reads (C : Matrix H H ℝ) (P : Matrix H I ℝ) (r d t : ℕ) : Prop :=
  ∀ {L Z : Type} [Fintype L] [Fintype Z] {Q : Matrix Z (H × L) ℝ} {D : Matrix Z Z ℝ},
    Contractive Q → Contractive D → Angle.mass D ≤ r →
    ∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q P w ≤ ((scale d t)^2)⁻¹ →
      probe (D * Q) C w ≤ ((t:ℝ)^(4*d+30))⁻¹ / 4

theorem cut (r d : ℕ) (ht : 0 < t) {C : Matrix H H ℝ} (hc : Angle.mass C ≤ 1) :
    ∃ P : Matrix H (Fin (width r d t)) ℝ, Angle.mass P ≤ 1 ∧ Reads C P r d t := by
  obtain ⟨P,W,hg,hP,hW⟩ := cut_rank_right C (width_pos r d ht) hc
  refine ⟨P,hP,?_⟩
  intro L Z _ _ Q D hQ hD hm w hw hp
  apply (cut_rank_estimate (by positivity) hg hW hQ hD hw).trans
  exact (add_le_add hp (mul_le_mul_of_nonneg_left hm (by positivity))).trans
    (width_charge r d ht)

theorem supported (r d : ℕ) (ht : 0 < t) {C : Matrix H H ℝ} (hc : Angle.mass C ≤ 1) :
    ∃ P : Matrix H H ℝ, Angle.mass P ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (width r d t) → P i j = 0) ∧ Reads C P r d t := by
  by_cases hm : width r d t ≤ Fintype.card H
  · obtain ⟨P,hP,he⟩ := cut r d ht hc
    let z := cutEmbedding H hm
    refine ⟨cutPad z P,(cut_pad_mass z P).trans_le hP,?_,?_⟩
    · intro i j hj
      apply cut_pad_out
      rintro ⟨a,rfl⟩
      exact hj (by rw [cutSupport,dite_eq_left hm]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    intro L Z _ _ Q D hQ hD hd w hw hp
    exact he hQ hD hd w hw ((cut_pad_probe z P Q w).symm.trans_le hp)
  refine ⟨C,hc,?_,?_⟩
  · intro i j hj
    exact (hj (by rw [cutSupport,dite_eq_right hm]; exact mem_univ _)).elim
  intro L Z _ _ Q D _ hD _ w _ hp
  exact ((dim_probe Q C w hD).trans hp).trans
    ((le_add_of_nonneg_right (by positivity)).trans (width_charge r d ht))

end LogRank.PrismSweep

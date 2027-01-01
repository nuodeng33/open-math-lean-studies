module

public import LogRank.GlideAimCut

/-! Uniform control of the chosen direction with gain depending on the left tensor power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d E r t u k : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y}

open MatchScale (cutWidth)
open Aim (cutScale cut_rank_charge level)

/-- Either the prescribed direction is small or it misses every top direction by the specified gain. -/
theorem Good.level_le {M : Matrix H L ℝ} {v : H → ℝ} {τ s : ℝ}
    (h : Good M v τ k) (hs : 0 ≤ s) (hop : opLE M s) :
    level M v ≤ max τ (s/gain k) := by
  rcases h with h|h
  · exact h.trans (le_max_left _ _)
  have ha : gain k * level M v < s := by
    by_contra! hx
    apply h
    intro w
    exact (hop w).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hx _) (Angle.nn _))
  exact ((le_div_iff₀' (gain_pos k)).mpr ha.le).trans (le_max_right _ _)

/-- Choose a common population and supported probe before the test maps are supplied. -/
theorem crossed_contraction_supported (A : Y → Matrix H I ℝ) (v : Y → H → ℝ) (hr : r ≤ u^E)
    (hR₀ : Room d E u t k) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r)
    (hv : ∀ i, v i ⬝ᵥ v i = 1) (hvr : listRank v ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (cutWidth r d t) → R i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+16) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d t)^2)⁻¹) →
      U.card ≤ 2 * (small U A v S ((t^d:ℕ):ℝ)⁻¹ k).card := by
  by_cases hm : cutWidth r d t ≤ Fintype.card H
  · obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_cut A v hr hR₀ hT hA hspan hv hvr
    let z := cutEmbedding H hm
    refine ⟨U,hs,cutPad z R,hu,(cut_pad_mass z R).trans_le hR,?_,hc,?_⟩
    · intro i j hj
      apply cut_pad_out
      rintro ⟨a,rfl⟩
      exact hj (by rw [cutSupport,dite_eq_left hm]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    intro L K _ _ Q S hQ hS b hb he hp
    exact hcross L K Q S hQ hS b hb he (fun w hw => (cut_pad_probe z R Q w).symm.trans_le
      (hp w hw))
  obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_rank A v hr hR₀ hT hA hspan hv hvr
  refine ⟨U,hs,R,hu,hR,?_,hc,?_⟩
  · intro i j hj
    exact (hj (by rw [cutSupport,dite_eq_right hm]; exact mem_univ _)).elim
  intro L K _ _ Q S hQ hS b hb he hp
  have hprice : ((cutScale d t)^2)⁻¹ ≤ ((t:ℝ)^(2*d+30))⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans (cut_rank_charge r d hR₀.pos)
  exact hcross L K Q S hQ hS b hb he (fun w hw => (hp w hw).trans hprice)

end LogRank.GlideAim

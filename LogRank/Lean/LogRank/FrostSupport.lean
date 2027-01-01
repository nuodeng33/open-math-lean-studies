module

public import LogRank.FrostCut

/-! Uniform crossed contraction with separate precision and matching parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}
variable {T : Finset Y}

open MatchScale (cutWidth cutScale cut_rank_charge)

/-- For N = t^d the squared scale is 4 N^4 t^30, and the
retention price is N^4 t^8 times the logarithm of the list rank plus one.
All subsequent tests see the same population and the same probe. -/
theorem crossed_contraction_supported (A : Y → Matrix H I ℝ) (hr : r ≤ t^e)
    (hR₀ : Scale d e t) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (cutWidth r d t) → R i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ (t:ℝ)^(4*d+8) * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale d t)^2)⁻¹) →
      U.card ≤ 2 * (small U A S ((t^d:ℕ):ℝ)⁻¹).card := by
  by_cases hm : cutWidth r d t ≤ Fintype.card H
  · obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_cut A hr hR₀ hT hA hspan
    let z := cutEmbedding H hm
    refine ⟨U,hs,cutPad z R,hu,(cut_pad_mass z R).trans_le hR,?_,hc,?_⟩
    · intro i j hj
      apply cut_pad_out
      rintro ⟨a,rfl⟩
      exact hj (by rw [cutSupport,dite_eq_left hm]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    intro L K _ _ Q S hQ hS b hb he hp
    exact hcross L K Q S hQ hS b hb he (fun w hw => (cut_pad_probe z R Q w).symm.trans_le
      (hp w hw))
  obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_rank A hr hR₀ hT hA hspan
  refine ⟨U,hs,R,hu,hR,?_,hc,?_⟩
  · intro i j hj
    exact (hj (by rw [cutSupport,dite_eq_right hm]; exact mem_univ _)).elim
  intro L K _ _ Q S hQ hS b hb he hp
  have hprice : ((cutScale d t)^2)⁻¹ ≤ ((t:ℝ)^(4*d+30))⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans (cut_rank_charge r d hR₀.pos)
  exact hcross L K Q S hQ hS b hb he (fun w hw => (hp w hw).trans hprice)

end LogRank.Frost

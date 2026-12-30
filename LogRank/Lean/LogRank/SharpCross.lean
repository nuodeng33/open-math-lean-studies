module

public import LogRank.SharpCrossCut

/-! A uniform square probe with prescribed support, intrinsic rank and
separate retention and energy costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {Y H I : Type} [Fintype H] [Fintype I] {n r e : ℕ} {T : Finset Y}

/-- For intrinsic rank at most n^e the logarithmic loss is charged at n^8
and the probe has amplitude 2 n^3. Both choices precede the test maps. -/
theorem crossed_contraction_supported (A : Y → Matrix H I ℝ) (hr : r ≤ n^e)
    (hn : 2^(8192*(e+3)) ≤ n) (hT : T.Nonempty) (hA : ∀ i, Angle.mass (A i) ≤ 1)
    (hspan : listRank (fun i => flat (A i)) ≤ r) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ, U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      (∀ i j, j ∉ cutSupport H (cutWidth r n) → R i j = 0) ∧
      log ((T.card:ℝ) / U.card) ≤ (n:ℝ)^8 * log ((r:ℝ) + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (Q : Matrix K (H × L) ℝ) (S : Matrix L I ℝ), Contractive Q → Contractive S →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((cutScale n)^2)⁻¹) →
      U.card ≤ 2 * (small U A S (n:ℝ)⁻¹).card := by
  by_cases hm : cutWidth r n ≤ Fintype.card H
  · obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_cut A hr hn hT hA hspan
    let z := cutEmbedding H hm
    refine ⟨U,hs,cutPad z R,hu,(cut_pad_mass z R).trans_le hR,?_,hc,?_⟩
    · intro i j hj
      apply cut_pad_out
      rintro ⟨a,rfl⟩
      exact hj (by rw [cutSupport,dite_eq_left hm]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩)
    intro L K _ _ Q S hQ hS b hb he hp
    exact hcross L K Q S hQ hS b hb he (fun w hw => (cut_pad_probe z R Q w).symm.trans_le
      (hp w hw))
  obtain ⟨U,hs,R,hu,hR,hc,hcross⟩ := crossed_contraction_rank A hr hn hT hA hspan
  refine ⟨U,hs,R,hu,hR,?_,hc,?_⟩
  · intro i j hj
    exact (hj (by rw [cutSupport,dite_eq_right hm]; exact mem_univ _)).elim
  intro L K _ _ Q S hQ hS b hb he hp
  have hprice : ((cutScale n)^2)⁻¹ ≤ ((n:ℝ)^6)⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans (cut_rank_charge r (positive hn))
  exact hcross L K Q S hQ hS b hb he (fun w hw => (hp w hw).trans hprice)

end LogRank.Jet.SharpCross

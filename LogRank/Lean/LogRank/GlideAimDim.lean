module

public import LogRank.GlideAimFamily

/-! No list hypothesis when the original matrices act on the same space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.GlideAim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d a E f r t u k : ℕ}

open Sieve (Covered colRank charge cutScale)

variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
    {F : Y → Matrix H J ℝ} {G : Y → Matrix H I ℝ} {B : Y → Matrix H L ℝ}
    {Q : Matrix Z (H × L) ℝ} {U V T : Finset Y}

theorem Right.of_post {A : Y → Matrix H I ℝ} {S : Matrix L I ℝ}
    {m : ℕ} (hr : S.rank ≤ m) : Right Q (fun i => A i * Sᵀ) U r d t m := by
  right
  left
  apply le_trans _ hr
  rw [← Matrix.finrank_range_mulVecLin S]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨(A i)ᵀ.col j,?_⟩
  change _ = (A i * Sᵀ)ᵀ.col j
  rw [transpose_mul,transpose_transpose]
  rfl

/-- The only dimension bound concerns H.
All matrices on H may be chosen after the common probe. -/
theorem in_dimension (F : Y → Matrix H J ℝ) (a : ℕ)
    (hR : Budget d E E u t k) (hT : T.Nonempty) (hF : ∀ i, Angle.mass (F i) ≤ 1)
    (hc : Fintype.card H ≤ u^E) :
    ∃ U ⊆ T, ∃ R : Matrix H H ℝ,
      U.Nonempty ∧ Angle.mass R ≤ 1 ∧
      log ((T.card:ℝ) / U.card) ≤ charge t d a * log ((Fintype.card H:ℝ)^2 + 1) ∧
      ∀ (L K : Type) [Fintype L] [Fintype K],
      ∀ (A : Y → Matrix H H ℝ) (Q : Matrix K (H × L) ℝ) (S : Matrix L H ℝ),
      Contractive Q →
      ∀ b : Y → K → ℝ, (∀ i ∈ U, b i ⬝ᵥ b i ≤ 1) →
      (∀ i ∈ U, flat (A i * Sᵀ) = Qᵀ *ᵥ b i) →
      (∀ w : L → ℝ, w ⬝ᵥ w = 1 → probe Q R w ≤ ((t:ℝ)^(2*d+2*a+30))⁻¹) →
      U.card ≤ 2 * (safe U F (fun i => A i * Sᵀ) t d a k).card := by
  have hle : colRank F ≤ Fintype.card H := list_le_card _
  obtain ⟨U,hs,R,hu,hm,hfee,h⟩ := nonlinear F a hR hT hF (hle.trans hc)
  refine ⟨U,hs,R,hu,hm,hfee.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) _) le_rfl))
      (zero_lt_one.trans (fee_gt hR a)).le
  intro L K _ _ A Q S hQ b hb he hp
  exact h L K Q _ hQ (Right.of_post (S.rank_le_card_width.trans hc)) b hb he hp

end LogRank.GlideAim

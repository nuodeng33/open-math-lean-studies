module

public import StructureCompetition.SignedGluing.NoShift

/-!
# Both remaining error ranges at a fixed prefix

FIVE-JOINT.md §2. A uniform bound from the trivial product suffices
when the tolerance reaches a fixed threshold or the inverse residue
is large compared with the reciprocal tolerance.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def fixedMultiplier (K M δ : ℝ) := max K (max (M/δ) (M*K))

variable {S : Set TrialSpace} {P : Prefix} {x : TrialSpace} {K M δ e : ℝ}

theorem gamma_bounded (hs : IsCompact S) (hd : ∀ x ∈ S, domain x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ P, TestPoint P x → gammaDist P x ≤ M := by
  have ht : ContinuousOn (fun x => trivialPoint (base x)) S := by
    intro y hy
    obtain ⟨_,h⟩ := hd _ hy
    have hp := h.regular.smooth
    exact (hp.top.square.vector.prodMk hp.oct.vector).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x => dist x (trivialPoint (base x))) S :=
    fun y hy => continuousWithinAt_id.dist (ht y hy)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 0 B,le_max_left ..,?_⟩
  intro y hy Q h
  have hb := hB y hy
  simp only [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,h.recover] at hb
  exact (gamma_close y (trivial_over Q)).trans (hb.trans (le_max_right ..))

theorem SmallRule.fixed (h : SmallRule S K δ) (hm : 0 ≤ M) (ht : gammaDist P x ≤ M)
    (hx : x ∈ S) (hp : TestPoint P x) (hn : residue P ≠ 0) (he : rhoUnsigned x < e) :
    gammaDist P x ≤ fixedMultiplier K M δ * (lossFactor (residue P) * e) := by
  let η := residue P
  have hk := zero_le_one.trans h.one
  have h₁ := (Metric.infDist_nonneg.trans_lt he).le
  have h₂ := factor_covers η h₁
  have h₃ := h₁.trans h₂
  rcases lt_or_ge e δ with hs|hs
  · rcases lt_or_ge (K*e) |η| with hr|hr
    · obtain ⟨σ,hσ⟩ := hp.unsigned he (hs.le.trans h.short)
      obtain ⟨hb,_,z,hz,hu⟩ := h.use _ hx P hp σ e hσ hs
      rw [no_shift h.one h₁ hr hb] at hz
      exact (gamma_close x hz).trans (hu.trans (mul_le_mul (le_max_left ..)
        (rate_linear hn h₁) (rate_nonneg _ h₁) (hk.trans (le_max_left ..))))
    have hη : η ≠ 0 := hn
    have h₄ : 1 ≤ K*(lossFactor η*e) := by
      rw [mul_left_comm]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (show |η|⁻¹ ≤ lossFactor η from le_max_right ..) (mul_nonneg hk h₁))
      exact (inv_mul_cancel₀ (abs_ne_zero.mpr hη)).symm.trans_le
        (mul_le_mul_of_nonneg_left hr (by positivity))
    apply ht.trans
    apply (le_mul_of_one_le_right hm h₄).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) h₃
  apply ht.trans
  have h₄ : M ≤ M/δ*(lossFactor η*e) :=
    (div_mul_cancel₀ M h.positive.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hs.trans h₂) (div_nonneg hm h.positive.le))
  exact h₄.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) h₃)

end
end StructureCompetition.SignedGluing

module

public import LogRank.JetRankFrame

/-! The entropy charge uses the actual coefficient span, with simultaneous regularity in the original coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Real
variable {H K Y : Type} [Fintype H] [Fintype K]
  {U T : Finset Y} {a : ℝ} {r : ℕ} {b : Y → K → ℝ}

theorem rank_regular_image (h : Regular a b U) {D : Matrix H K ℝ}
    (hd : Contractive D) {v : Y → H → ℝ} (he : ∀ i, v i = D *ᵥ b i) :
    Regular a v U := by
  refine ⟨h.1,?_⟩
  intro J _ Q hQ V hs hv
  have hh := h.2 _ (dim_compose hQ hd) V hs hv
  simpa only [test,he,mulVec_mulVec] using hh

theorem rank_regular (ha : 1 < a) (ht : T.Nonempty) (hb : ∀ i, b i ⬝ᵥ b i ≤ 1)
    (hr : listRank b ≤ r) :
    ∃ U ⊆ T, log ((T.card:ℝ) / U.card) ≤ a * log ((r:ℝ) + 1) ∧ Regular a b U := by
  obtain ⟨D⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range b))
  have hm (i : Y) : b i ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨U,hs,hc,h⟩ := sample_regular (w := fun i => D.Bᵀ *ᵥ b i) ha ht
    (fun i => (D.bill (hm i)).trans_le (hb i))
  refine ⟨U,hs,?_,rank_regular_image h (dim_frame_basis D) ?_⟩
  · rw [Fintype.card_fin] at hc
    have hd : (listRank b:ℝ) ≤ r := by exact_mod_cast hr
    exact hc.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (add_le_add hd le_rfl)) (zero_lt_one.trans ha).le)
  intro i
  rw [mulVec_mulVec]
  exact (D.fix (hm i)).symm

end LogRank.Jet

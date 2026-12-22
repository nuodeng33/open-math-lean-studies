module

public import StructureCompetition.TranslatedMatrices.Partial

/-! Testing the partial integrals on finitely many rows and a countable dense set. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter MeasureTheory TopologicalSpace
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat n} {κ : ℝ}

variable {W : Space n}

theorem ae_vanishes [IsFiniteMeasure μ] (h : Entries μ A)
    (hv : ∀ S, MeasurableSet S → Vanishes W (aggregate (μ.restrict S) A)) :
    ∀ᵐ w ∂μ, Vanishes W (A w) := by
  have hh : ∀ᵐ w ∂μ, ∀ i j, block (A w) W i j = 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    have he : (fun w => pair (A w) (row W i) (row W j)) =ᵐ[μ] 0 := by
      apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      · exact fun _ _ _ => (h.test _ _).integrableOn
      intro S hS _
      rw [aggregate_pair (h.restrict S)]
      exact hv S hS _ _ (row_perp _ _) (row_perp _ _)
    exact he
  exact hh.mono fun _ hw => vanishes_of_block hw

lemma quad_cont (B : Mat n) : Continuous (quad B) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

theorem ae_psd (h : Entries μ A) (hs : ∀ᵐ w ∂μ, (A w).IsSymm)
    (hp : ∀ S, MeasurableSet S → (aggregate (μ.restrict S) A).PosSemidef) :
    ∀ᵐ w ∂μ, (A w).PosSemidef := by
  let u := denseSeq (Vec n)
  have hh : ∀ᵐ w ∂μ, ∀ k, 0 ≤ quad (A w) (u k) := by
    apply ae_all_iff.mpr
    intro k
    refine ae_nonneg_of_forall_setIntegral_nonneg (h.test (u k) (u k)) ?_
    intro S hS _
    unfold quad
    rw [aggregate_pair (h.restrict S)]
    exact (psd_iff (aggregate_symm ((ae_mono Measure.restrict_le_self) hs))).mp (hp S hS) _
  filter_upwards [hs,hh] with w hw hu
  refine (psd_iff hw).mpr fun x => ?_
  have hi : Set.range u ⊆ {y | 0 ≤ quad (A w) y} := by
    rintro _ ⟨k,rfl⟩
    exact hu k
  exact closure_minimal hi (isClosed_le continuous_const (quad_cont _)) (denseRange_denseSeq _ x)

end

end StructureCompetition.TranslatedMatrices

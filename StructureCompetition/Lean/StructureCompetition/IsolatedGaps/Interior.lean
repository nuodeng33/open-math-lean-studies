module

public import StructureCompetition.IsolatedGaps.Derivative

/-! The derivative witness lies in a full open family of genuine 44-to-56 promotions for each sign. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Topology Filter
open scoped Polynomial
noncomputable section

def stepRead (l : Level) (σ : Side) (c : ℝ) (Z : ℝ[X]) :=
  ∃ x : Space l, Hit l σ c (encode l 1 x) ∧
    Output (augment (old (chosenP l σ x) l) (encode l 1 x)) 1 Z

lemma step_gate {l : Level} {σ : Side} {c : ℝ} {Z : ℝ[X]} (h : stepRead l σ c Z) :
    ∃ W, Basic l c W ∧ ∃ S, Program W 1 S ∧ Z ∈ S := by
  obtain ⟨x,hx,ho⟩ := h
  exact ⟨_,source_state hx,ho⟩

lemma step_closed_scale {l : Level} {σ : Side} {c : ℝ} {Z : ℝ[X]} (h : stepRead l σ c Z)
    (a : ℝ) : stepRead l σ c (C a * Z) := by
  obtain ⟨x,hx,W,hw,hz⟩ := h
  exact ⟨x,hx,W,hw,mul_C_mem _ hz⟩

lemma source_open (l : Level) (σ : Side) (c : ℝ) :
    ∀ᶠ u in 𝓝 (basePoint l σ), Hit l σ c (encode l 1 u.1) := by
  have ht : Continuous (fun u : ParamSpace l => test l σ c u.1) :=
    (SemiGeometry.poly_continuous (test_polynomial l σ c)).comp continuous_fst
  have h₁ := seed_decode l σ
  have he : encode l 1 (basePoint l σ).1 = seedQ l σ := (seed_head l σ).encode_decode
  have h : test l σ c (basePoint l σ).1 < 0 := by
    rw [test,margin,he,h₁.1,h₁.2]
    exact sub_neg.mpr (seed_strict l σ c)
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds h)] with u hu
  exact (single_test l σ c u.1).mpr (le_of_lt hu)

def center56 (σ : Side) : Space .eight := targetMap .seven .eight σ (basePoint .seven σ)

theorem open_normal_promotion (σ : Side) (c : ℝ) :
    ∀ᶠ y in 𝓝 (center56 σ), stepRead .seven σ c (encode .eight 1 y) := by
  have hm : Level.eight.height = Level.seven.height+3 := rfl
  rw [center56,← open_promotion_map hm σ,eventually_map]
  filter_upwards [source_open .seven σ c] with u hu
  rw [target_encode hm]
  exact ⟨u.1,hu,_,promoted_state _ _ _ _ (by simp),new_mem _ _⟩

theorem image_interior (σ : Side) (c : ℝ) :
    center56 σ ∈ interior {y : Space .eight | stepRead .seven σ c (encode .eight 1 y)} :=
  mem_interior_iff_mem_nhds.mpr (open_normal_promotion σ c)

end

end StructureCompetition.IsolatedGaps

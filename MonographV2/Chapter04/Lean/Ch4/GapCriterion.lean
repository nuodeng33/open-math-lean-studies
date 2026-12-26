import Ch4.Comparison
import Ch4.Dense

/-! The last quantifier in Chapter 4. A positive error requires one
target missed uniformly by all the actual limiting planes. -/
namespace MultiplicationBudget.DropUnion
open Set Metric JointDensity
noncomputable section

theorem positive_error_iff (x : E32) :
    0 < infDist (BCScalar.encode x) (closure exactOutputs) ↔
      ∀ P ∈ OmegaUnion, matVec33 P x ≠ x := by
  have h : BCScalar.encode x ∈ closure exactOutputs ↔
      ∃ P ∈ OmegaUnion, matVec33 P x = x := by
    rw [actual_wireUnion_closed_eq]
    constructor
    · rintro ⟨y,hy,he⟩
      exact BCScalar.encode.injective he ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  have h₀ := isClosed_closure.mem_iff_infDist_zero
    (charts_nonempty.mono charts_subset_exact).closure (x:=BCScalar.encode x)
  constructor
  · intro hp P hP he
    exact hp.ne' (h₀.mp (h.mpr ⟨P,hP,he⟩))
  intro hn
  apply lt_of_le_of_ne infDist_nonneg
  intro he
  obtain ⟨P,hP,hfix⟩ := h.mp (h₀.mpr he.symm)
  exact hn _ hP hfix

theorem positive_worst_iff_fixed_target :
    0 < worst (closure exactOutputs) ↔
      ∃ x : E32, x (Fin.last 32) ≠ 0 ∧ normSq33 x = 1 ∧
        ∀ P ∈ OmegaUnion, matVec33 P x ≠ x := by
  constructor
  · intro h
    obtain ⟨y,hy,hpos⟩ : ∃ y ∈ exactShell, 0 < infDist y (closure exactOutputs) := by
      by_contra! he
      exact h.not_ge ((shell_supremum _).2 (by rintro _ ⟨v,hv,rfl⟩;exact he _ hv))
    obtain ⟨x,rfl⟩ := BCScalar.encode.surjective y
    refine ⟨x,hy.2,?_,(positive_error_iff x).mp hpos⟩
    rw [←encode_normSq33,mem_shell.mp hy.1,one_pow]
  rintro ⟨x,_,_,hn⟩
  refine lt_of_le_of_ne (worst_nonneg _) ?_
  intro he
  have hc := fullCoverage_iff_degree.mpr (dSix_iff_zero.mpr he.symm)
  obtain ⟨P,hP,hh⟩ := fullCoverage_iff_all_planes.mp hc x
  exact hn P hP hh

theorem uniform_projection_gap :
    0 < worst (closure exactOutputs) ↔
      ∃ x : E32, x (Fin.last 32) ≠ 0 ∧ normSq33 x = 1 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ OmegaUnion, normSq33 (matVec33 P x) ≤ 1-δ := by
  rw [positive_worst_iff_fixed_target]
  constructor
  · rintro ⟨x,hx,hu,hn⟩
    obtain ⟨P,_,hm,he⟩ := published_prop46 x
    refine ⟨x,hx,hu,_,sq_pos_of_pos ((positive_error_iff x).mpr hn),?_⟩
    rw [he,hu,sub_sub_cancel]
    exact hm
  rintro ⟨x,hx,hu,δ,hδ,h⟩
  refine ⟨x,hx,hu,?_⟩
  intro P hP he
  have hh := h _ hP
  rw [he,hu] at hh
  linarith only [hh,hδ]

theorem full_error_iff_uniform_projection_gap :
    0 < worst (closure fullOutputs) ↔
      ∃ x : E32, x (Fin.last 32) ≠ 0 ∧ normSq33 x = 1 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ OmegaUnion, normSq33 (matVec33 P x) ≤ 1-δ := by
  rw [←uniform_projection_gap]
  obtain ⟨C,hC,hl,hu⟩ := published_degree32_comparison
  exact ⟨fun h => h.trans_le hl,fun h => pos_of_mul_pos_right (h.trans_le hu) hC.le⟩

#print axioms positive_error_iff
#print axioms positive_worst_iff_fixed_target
#print axioms uniform_projection_gap
#print axioms full_error_iff_uniform_projection_gap
end
end MultiplicationBudget.DropUnion

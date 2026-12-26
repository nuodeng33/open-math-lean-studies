import DropUnion.MovingGramAnnihilator

/-! Orthogonal projectors for flags of any length in coefficient space. -/
namespace MultiplicationBudget.DropUnion.LowFlags
open Set Filter Topology
open scoped Matrix
noncomputable section

abbrev Square := Matrix (Fin 33) (Fin 33) ℝ

def projectsOnto (P : Square) (W : Submodule ℝ E32) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ ∀ x : E32, P *ᵥ x = x ↔ x ∈ W

def project {n : ℕ} (F : Fin n → E32) : Square := 1-gramAnnMatrix F

variable {n : ℕ} {F : Fin n → E32}

theorem project_formula (F : Fin n → E32) :
    project F = coeffColumns F * (coeffGram F)⁻¹ * (coeffColumns F)ᵀ := by
  rw [project,gramAnnMatrix,sub_sub_cancel]

theorem project_is_orthogonal (h : LinearIndependent ℝ F) :
    projectsOnto (project F) (Submodule.span ℝ (range F)) := by
  have hQ : (coeffGram F)ᵀ = coeffGram F := by
    rw [coeffGram,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hF : project F * coeffColumns F = coeffColumns F := by
    have hu := isUnit_iff_ne_zero.mpr (coeffGram_det_ne h)
    rw [project_formula,Matrix.mul_assoc]
    change coeffColumns F * (coeffGram F)⁻¹ * coeffGram F = _
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  refine ⟨?_,?_,?_⟩
  · rw [project_formula,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv,hQ,Matrix.mul_assoc]
  · calc
      _ = project F * (coeffColumns F * (coeffGram F)⁻¹ * (coeffColumns F)ᵀ) :=
        congrArg (project F * ·) (project_formula F)
      _ = _ := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hF,←project_formula]
  intro x
  rw [←gramAnn_ker_iff h x]
  change (1-gramAnnMatrix F) *ᵥ x = x ↔ gramAnnMatrix F *ᵥ x = 0
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_self]

theorem project_continuous (h : LinearIndependent ℝ F) : ContinuousAt project F :=
  continuousAt_const.sub (gramAnnMatrix_continuousAt h)

theorem project_limit {G : ℝ → Fin n → E32}
    (h : LinearIndependent ℝ F) (ht : Tendsto G (𝓝[≠] (0:ℝ)) (𝓝 F)) :
    Tendsto (fun t => project (G t)) (𝓝[≠] (0:ℝ)) (𝓝 (project F)) :=
  (project_continuous h).tendsto.comp ht

#print axioms Square
#print axioms projectsOnto
#print axioms project
#print axioms project_formula
#print axioms project_is_orthogonal
#print axioms project_continuous
#print axioms project_limit
end
end MultiplicationBudget.DropUnion.LowFlags

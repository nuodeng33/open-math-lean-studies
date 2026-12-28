module

public import StructureCompetition.SemiGeometry.Compose

/-! Piecewise continuous choice for arbitrary finite-dimensional real fibers. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Module
open scoped Polynomial Classical
noncomputable section

abbrev Model (n : ℕ) := Fin n → ℝ

def joinCoord (n : ℕ) : (Model n × ℝ) ≃ₗ[ℝ] Model (n+1) :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Model,finrank_prod])

def fromModel (F : Type*) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] :
    Model (finrank ℝ F) ≃ₗ[ℝ] F :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Model])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma model_sections (n : ℕ) (S : Set (E × Model n)) (h : Semi (fun z => z ∈ S)) :
    Sections S := by
  induction n with
  | zero =>
    refine Covered.single ⟨h.project_fst,fun _ => 0,continuousOn_const,?_⟩
    rintro _ ⟨⟨a,b⟩,ha,rfl⟩
    change (a,(0:Model 0)) ∈ S
    rwa [Subsingleton.elim (0:Model 0) b]
  | succ n ih =>
    exact sections_transfer (joinCoord n) (sections_step (semi_pull _ h) ih)

theorem vector_sections {S : Set (E × F)} (h : Semi (fun z => z ∈ S)) : Sections S :=
  sections_transfer (fromModel F) (model_sections _ _ (semi_pull _ h))

theorem continuous_selection_cover {S : Set (E × F)} (h : Semi (fun z => z ∈ S)) :
    ∃ C : Set (Set E), C.Finite ∧ ⋃₀ C = Prod.fst '' S ∧ ∀ A ∈ C,
      Semi (fun x => x ∈ A) ∧ ∃ f : E → F, ContinuousOn f A ∧ ∀ x ∈ A, (x,f x) ∈ S :=
  (vector_sections h).finite

end

end StructureCompetition.SemiGeometry

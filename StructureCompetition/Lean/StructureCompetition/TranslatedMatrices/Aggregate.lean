module

public import StructureCompetition.TranslatedMatrices.Rayleigh
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Entrywise integration of a family of matrices and its bilinear tests. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def aggregate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Mat n) : Mat n :=
  Matrix.of fun i j => ∫ w, A w i j ∂μ

def Entries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Mat n) :=
  ∀ i j, Integrable (fun w => A w i j) μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat n} {κ : ℝ}

lemma Entries.restrict (h : Entries μ A) (S : Set Ω) : Entries (μ.restrict S) A :=
  fun i j => (h i j).integrableOn

lemma aggregate_split (h : Entries μ A) {S : Set Ω} (hs : MeasurableSet S) :
    aggregate (μ.restrict S) A + aggregate (μ.restrict Sᶜ) A = aggregate μ A := by
  ext i j
  exact integral_add_compl hs (h i j)

lemma aggregate_symm (h : ∀ᵐ w ∂μ, (A w).IsSymm) : (aggregate μ A).IsSymm := by
  apply Matrix.ext
  intro i j
  change (∫ w, A w j i ∂μ) = ∫ w, A w i j ∂μ
  apply integral_congr_ae
  filter_upwards [h] with w hw
  exact congrArg (fun M : Mat n => M i j) hw.eq

lemma Entries.mul (h : Entries μ A) (x : Vec n) (i : Fin n) :
    Integrable (fun w => (A w *ᵥ x) i) μ :=
  integrable_finsetSum (f := fun j w => A w i j*x j) Finset.univ
    (fun j _ => (h i j).mul_const _)

lemma Entries.test (h : Entries μ A) (x y : Vec n) :
    Integrable (fun w => pair (A w) x y) μ :=
  integrable_finsetSum (f := fun i w => x i * (A w *ᵥ y) i) Finset.univ
    (fun i _ => (h.mul y i).const_mul _)

lemma aggregate_mul (h : Entries μ A) (x : Vec n) (i : Fin n) :
    (∫ w, (A w *ᵥ x) i ∂μ) = (aggregate μ A *ᵥ x) i := by
  change (∫ w, ∑ j, A w i j*x j ∂μ) = ∑ j, (∫ w, A w i j ∂μ)*x j
  rw [integral_finsetSum _ (fun j _ => (h i j).mul_const (x j))]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

theorem aggregate_pair (h : Entries μ A) (x y : Vec n) :
    (∫ w, pair (A w) x y ∂μ) = pair (aggregate μ A) x y := by
  change (∫ w, ∑ i, x i*(A w *ᵥ y) i ∂μ) = ∑ i, x i*(aggregate μ A *ᵥ y) i
  rw [integral_finsetSum _ (fun i _ => (h.mul y i).const_mul (x i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,aggregate_mul h]

end

end StructureCompetition.TranslatedMatrices

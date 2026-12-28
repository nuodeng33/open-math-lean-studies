module

public import SignCompetition.Competition

/-!
Keep the entire two-band sup norm in a finite-dimensional ambient
space, spanned by the target and the traces of the monomials.
The inclusion is a closed embedding. Hence relative openness, all
Glaeser tests, and the stable core give the same weight subsets as
the original continuous-function codomain.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget StructureCompetition Filter Topology

namespace SignCompetition

def ambient (m : ℕ) (a : ℝ) : Submodule ℝ (Trace a) :=
  Submodule.span ℝ (insert (goal a) ((fun i : ℕ => view a (X^i)) '' Iic (2^m)))

instance ambient_finite (m : ℕ) (a : ℝ) : FiniteDimensional ℝ (ambient m a) :=
  FiniteDimensional.span_of_finite ℝ (((finite_Iic (2^m : ℕ)).image _).insert _)

def target (m : ℕ) (a : ℝ) : ambient m a :=
  ⟨goal a, Submodule.subset_span (mem_insert _ _)⟩

def atom (m : ℕ) (a : ℝ) (i : Fin (2^m+1)) : ambient m a :=
  ⟨view a (X^i.val), Submodule.subset_span
    (Or.inr ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)⟩

def finiteOutput (m : ℕ) (a : ℝ) (z : Params m) : ambient m a :=
  ∑ i : Fin (2^m+1), (program m z).coeff i.val • atom m a i

theorem outputs_agree (m : ℕ) (a : ℝ) (z : Params m) :
    (finiteOutput m a z).val = output m a z := by
  unfold finiteOutput
  rw [Submodule.coe_sum]
  apply ContinuousMap.ext
  intro x
  have hd := Nat.lt_succ_of_le (program_feasible m z).bound
  simp only [sum_apply, Submodule.coe_smul_of_tower, smul_apply,
    atom, output, view, ContinuousMap.coe_mk, eval_pow, eval_X, eval_eq_sum_range' hd,
    Finset.sum_range]
  apply Prod.ext
  · simp [Prod.fst_sum, smul_eq_mul]
  · simp [Prod.snd_sum, smul_eq_mul]

theorem finite_dist (m : ℕ) (a : ℝ) (z : Params m) :
    dist (target m a) (finiteOutput m a z) = dist (goal a) (output m a z) := by
  change dist (goal a) (finiteOutput m a z).val = _
  rw [outputs_agree]

theorem finite_value (m : ℕ) (a : ℝ) :
    Metric.infDist (target m a) (range (finiteOutput m a)) = E m a := by
  apply le_antisymm
  · apply le_E
    intro p hp ε he
    obtain ⟨z, rfl⟩ := compile hp
    apply (Metric.infDist_le_dist_of_mem (mem_range_self z)).trans
    rw [finite_dist]
    exact dist_le_iff.mpr he
  · apply (Metric.le_infDist (range_nonempty _)).mpr
    rintro _ ⟨z, rfl⟩
    rw [finite_dist]
    exact E_le (program_feasible m z) (dist_le_iff.mp le_rfl)

section Embedding
variable {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : IsClosedEmbedding g) (f : P → X)

include hg in
theorem step_comp_embedding (S : Set P) :
    glaeserStep (g ∘ f) S = glaeserStep f S := by
  ext p
  simp only [mem_glaeserStep_iff, range_comp, hg.closure_image_eq, image_comp]
  simp only [Function.comp_apply, ← hg.isEmbedding.map_nhdsWithin_eq, Filter.mem_map,
    hg.injective.preimage_image]

include hg in
theorem robust_comp_embedding : robustLocus (g ∘ f) = robustLocus f := by
  rw [robustLocus, robustLocus, ← glaeserStep_univ, ← glaeserStep_univ,
    step_comp_embedding hg]

include hg in
theorem stable_comp_embedding : stableCore (g ∘ f) = stableCore f := by
  have h (S : Set P) : IsOpenMap (restrictToTarget (g ∘ f) S) ↔
      IsOpenMap (restrictToTarget f S) := by
    rw [isOpenMap_restrictToTarget_iff_subset_glaeserStep, step_comp_embedding hg,
      isOpenMap_restrictToTarget_iff_subset_glaeserStep]
  exact Subset.antisymm
    (subset_stableCore_of_isOpenMap _ ((h _).mp (isOpenMap_restrictToTarget_stableCore _)))
    (subset_stableCore_of_isOpenMap _ ((h _).mpr (isOpenMap_restrictToTarget_stableCore _)))

end Embedding

theorem embed_ambient (m : ℕ) (a : ℝ) :
    IsClosedEmbedding (Subtype.val : ambient m a → Trace a) :=
  (ambient m a).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal

theorem output_comp (m : ℕ) (a : ℝ) : output m a = Subtype.val ∘ finiteOutput m a :=
  funext fun z => (outputs_agree m a z).symm

theorem robust_agrees (m : ℕ) (a : ℝ) :
    robustLocus (output m a) = robustLocus (finiteOutput m a) := by
  rw [output_comp, robust_comp_embedding (embed_ambient m a)]

theorem stable_agrees (m : ℕ) (a : ℝ) :
    stableCore (output m a) = stableCore (finiteOutput m a) := by
  rw [output_comp, stable_comp_embedding (embed_ambient m a)]

end SignCompetition

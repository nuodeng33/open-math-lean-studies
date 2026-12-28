module

public import StructureCompetition.Symmetric.RawThin
public import StructureCompetition.Symmetric.ComponentErrors

/-!
# Menu transfer for raw parameters and other presentations

Equality of the *families* of attainable sets, allowing repetitions,
gives equality of every menu error. A single full component suffices
for zero error. Neither assertion needs a finiteness hypothesis.
-/

@[expose] public section
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
variable {ι κ : Type*}

section Reindex

variable {X : Type*} [PseudoMetricSpace X]

private lemma menu_values_subset {S : ι → Set X} {T : κ → Set X}
    (h : Set.range S ⊆ Set.range T) (K : Set X) (j : ℕ) :
    {r : ℝ | ∃ (D : Finset ι) (hD : D.Nonempty), D.card ≤ j ∧ r = menuErr S K D hD} ⊆
    {r : ℝ | ∃ (D : Finset κ) (hD : D.Nonempty), D.card ≤ j ∧ r = menuErr T K D hD} := by
  classical
  obtain ⟨f,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp h
  rintro _ ⟨D,hD,hj,rfl⟩
  refine ⟨D.image f,hD.image f,Finset.card_image_le.trans hj,?_⟩
  unfold menuErr menuPointErr strategyErr closedAttainable
  simp only [Finset.inf'_image, Function.comp_def]

/-- Compressing duplicate labels preserves each set of possible menu
errors, hence its infimum. This works for arbitrary test sets. -/
theorem menu_errors_of_range_eq {S : ι → Set X} {T : κ → Set X}
    (h : Set.range S = Set.range T) (K : Set X) :
    W_inf S K = W_inf T K ∧ ∀ j, W S K j = W T K j := by
  have hu : (⋃ i, S i) = ⋃ k, T k := by
    rw [← Set.sUnion_range, ← Set.sUnion_range, h]
  refine ⟨by simp only [W_inf, globalClosure, hu], fun j => ?_⟩
  exact congrArg sInf (Set.Subset.antisymm (menu_values_subset h.le K j)
    (menu_values_subset h.ge K j))

/-- A single full output makes every nonempty menu budget sufficient. -/
theorem menu_errors_of_full_output {S : ι → Set X} (h : ∃ c, S c = Set.univ) (K : Set X) :
    W_inf S K = 0 ∧ ∀ j ≥ 1, W S K j = 0 := by
  obtain ⟨c,hc⟩ := h
  have hu : globalClosure S = Set.univ := by
    unfold globalClosure
    rw [Set.iUnion_eq_univ_iff.mpr (fun x => ⟨c,by rw [hc]; trivial⟩), closure_univ]
  have hd (x : X) : Metric.infDist x Set.univ = 0 := Metric.infDist_zero_of_mem trivial
  have hz (f : X → ℝ) (hf : ∀ x, f x = 0) : sSup (f '' K) = 0 := by
    apply le_antisymm
    · apply Real.sSup_le _ le_rfl
      rintro _ ⟨x,_,rfl⟩; exact (hf x).le
    · apply Real.sSup_nonneg
      rintro _ ⟨x,_,rfl⟩; exact (hf x).ge
  refine ⟨hz _ (fun x => by rw [hu,hd]), fun j hj => ?_⟩
  let V := {r : ℝ | ∃ (D : Finset ι) (hD : D.Nonempty), D.card ≤ j ∧ r = menuErr S K D hD}
  have hV : ∀ r ∈ V, 0 ≤ r := by
    rintro _ ⟨D,hD,_,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,_,rfl⟩
    exact menuPointErr_nonneg _ _ _ _
  refine le_antisymm (csInf_le (show BddBelow V from ⟨0,hV⟩) ?_) (Real.sInf_nonneg hV)
  refine ⟨{c}, Finset.singleton_nonempty _, by simpa using hj, Eq.symm (hz _ ?_)⟩
  intro x
  simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, hc,
    closure_univ, hd]

end Reindex

theorem errors_of_range_eq (N : RealNorm (HermMat 𝕜 n))
    {S : ι → Set (HermMat 𝕜 n)} {T : κ → Set (HermMat 𝕜 n)}
    (h : Set.range S = Set.range T) :
    WithNorm.W_inf_norm N S = WithNorm.W_inf_norm N T ∧
      ∀ j, WithNorm.W_norm N S j = WithNorm.W_norm N T j := by
  apply menu_errors_of_range_eq
  let f := fun s : Set (HermMat 𝕜 n) => WithNorm.ofX N '' s
  change Set.range (f ∘ S) = Set.range (f ∘ T)
  rw [Set.range_comp,Set.range_comp,h]

theorem errors_of_full_output (N : RealNorm (HermMat 𝕜 n))
    {S : ι → Set (HermMat 𝕜 n)} (h : ∃ c, S c = Set.univ) :
    WithNorm.W_inf_norm N S = 0 ∧ ∀ j ≥ 1, WithNorm.W_norm N S j = 0 := by
  obtain ⟨c,hc⟩ := h
  apply menu_errors_of_full_output
  refine ⟨c,?_⟩
  rw [hc, Set.image_univ, Set.range_eq_univ.mpr (WithNorm.ofX N).surjective]

theorem raw_errors_of_full_output (N : RealNorm (HermMat 𝕜 n))
    (h : ∃ c, rawOutputs 𝕜 n m c = Set.univ) :
    WithNorm.W_inf_norm N (rawOutputs 𝕜 n m) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (rawOutputs 𝕜 n m) j = 0 :=
  errors_of_full_output N h

end StructureCompetition.RankOneAtom

import WeightedDilation

/-! Exact invariance for real programs on centered monic coefficient sets.
A measurable embedding allows the comparison for arbitrary subsets, without a
separate measurability hypothesis on the exact program image. -/
open Set MeasureTheory Polynomial MultiplicationBudget Matrix
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section

theorem coeffDilation_embedding {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    MeasurableEmbedding (coeffDilation d) := by
  refine ⟨?_, dilation_measurable d, ?_⟩
  · exact (show Function.LeftInverse (coeffDilation (fun i => (d i)⁻¹))
      (coeffDilation d) from dilation_inverse d hd).injective
  · intro s hs
    exact dilation_image_measurable d hd hs

theorem dilation_outer_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) (S : Set (ι → ℝ)) :
    volume (coeffDilation d '' S) = ENNReal.ofReal (∏ i, d i) * volume S := by
  let M := Matrix.diagonal d
  have hdet : M.det = ∏ i, d i := Matrix.det_diagonal
  have hp : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  have hn : M.det ≠ 0 := hdet ▸ hp.ne'
  have hm := Real.smul_map_diagonal_volume_pi hn
  have he : (M.mulVecLin : (ι → ℝ) → (ι → ℝ)) = coeffDilation d := by
    funext x i
    simp [M, coeffDilation, Matrix.mulVecLin_diagonal]
  change ENNReal.ofReal |M.det| • Measure.map M.mulVecLin volume = volume at hm
  rw [he, hdet, abs_of_pos hp] at hm
  have hme := coeffDilation_embedding d (fun i => (hd i).ne')
  have hv := congrArg (fun μ : Measure (ι → ℝ) => μ (coeffDilation d '' S)) hm
  rw [smul_apply, hme.map_apply, Set.preimage_image_eq _ hme.injective,
    smul_eq_mul] at hv
  exact hv.symm

def coveredRows (r m : ℕ) (S : Set (Fin (r-1) → ℝ)) : Set (Fin (r-1) → ℝ) :=
  {x | x ∈ S ∧ Computes (inputs ℝ) m (centeredPoly r x)}

def coverageFraction (r m : ℕ) (S : Set (Fin (r-1) → ℝ)) : ℝ≥0∞ :=
  volume (coveredRows r m S) / volume S

theorem weightedRows_inverse (r : ℕ) (L : ℝ) (hL : L ≠ 0) (x : Fin (r-1) → ℝ) :
    weightedRows r L⁻¹ (weightedRows r L x) = x := by
  unfold weightedRows
  simp only [inv_pow]
  exact dilation_inverse (fun i : Fin (r-1) => L ^ (r - i.val))
    (fun _ => pow_ne_zero _ hL) x

theorem weightedComputes_iff (r m : ℕ) (L : ℝ) (hL : 0 < L) (x : Fin (r-1) → ℝ) :
    Computes (inputs ℝ) m (centeredPoly r (weightedRows r L x)) ↔
    Computes (inputs ℝ) m (centeredPoly r x) := by
  refine ⟨fun h => ?_, weightedComputes r m L hL x⟩
  have hh := weightedComputes r m L⁻¹ (inv_pos.mpr hL) _ h
  rw [weightedRows_inverse r L hL.ne'] at hh
  exact hh

theorem coveredRows_dilate (r m : ℕ) (L : ℝ) (hL : 0 < L)
    (S : Set (Fin (r-1) → ℝ)) :
    coveredRows r m (weightedRows r L '' S) =
    weightedRows r L '' coveredRows r m S := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, (weightedComputes_iff r m L hL x).mp hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, weightedComputes r m L hL x hp⟩

/-- The exact fraction, with both numerator and denominator evaluated on
the dilated coefficient set. In particular this applies to a centered
monic cube at every degree and at every multiplication budget. -/
theorem coverageFraction_dilate (r m : ℕ) (L : ℝ) (hL : 0 < L)
    (S : Set (Fin (r-1) → ℝ)) :
    coverageFraction r m (weightedRows r L '' S) = coverageFraction r m S := by
  let d : Fin (r-1) → ℝ := fun i => L ^ (r - i.val)
  have hd (i) : 0 < d i := pow_pos hL _
  have hp : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd i
  unfold coverageFraction
  rw [coveredRows_dilate r m L hL]
  change volume (coeffDilation d '' coveredRows r m S) / volume (coeffDilation d '' S) = _
  rw [dilation_outer_volume d hd, dilation_outer_volume d hd]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

#print axioms dilation_outer_volume
#print axioms weightedComputes_iff
#print axioms coveredRows_dilate
#print axioms coverageFraction_dilate
end
end ChapterSixVolume

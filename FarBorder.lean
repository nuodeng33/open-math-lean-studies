module

public import NodalCofactors
public import NormalizedChamber

@[expose] public section

/-! True distant-node block identity, in a chart regular at zero inverse
separation. Covers both L (§2) and K (§4 and §5). -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def distantNodes (c : ι → ℝ) (t : ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim c (fun _ => t⁻¹)

def distantV (c : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1-t*c i)⁻¹

/-- g=0 denotes L; g=1 denotes K. Only the appended row scale is removed. -/
def distantBlock (A : Matrix ι ι ℝ) (c : ι → ℝ) (g t : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  fromBlocks (A - diagonal (fun i => t * distantV c t i))
    (Matrix.of fun i _ => -(t * distantV c t i)) (Matrix.of fun _ j => distantV c t j)
    (Matrix.of fun _ _ => g + ∑ i, distantV c t i)

def distantWeights (d : ι → ℝ) (b : ℝ) : ι ⊕ Unit → ℝ := Sum.elim d (fun _ => b)

theorem ordinaryL_diag_all (c : ι → ℝ) (i : ι) :
    ordinaryL c i i = ∑ j : ι, (c i - c j)⁻¹ := by
  simp only [ordinaryL, if_true]
  exact Finset.sum_erase _ (by simp)

omit [Fintype ι] [DecidableEq ι] in
theorem distantV_guard (c : ι → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hv : ∀ i, 1 - t * c i ≠ 0) (i : ι) :
    (t⁻¹ - c i)⁻¹ = t * distantV c t i := by
  unfold distantV
  rw [show t⁻¹ - c i = (1 - t*c i) * t⁻¹ from by field_simp]
  field_simp [ht, hv i]

theorem ordinary_distantBlock (c : ι → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hv : ∀ i, 1 - t*c i ≠ 0) :
    ordinaryL (distantNodes c t) =
      diagonal (distantWeights (fun _ => 1) t) * distantBlock (ordinaryL c) c 0 t := by
  have hplus (i : ι) : (t⁻¹ - c i)⁻¹ = t*distantV c t i := distantV_guard c ht hv i
  have hminus (i : ι) : (c i - t⁻¹)⁻¹ = -(t*distantV c t i) := by
    rw [← hplus, ← inv_neg, neg_sub]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst j
        rw [ordinaryL_diag_all, Fintype.sum_sum_type, Matrix.diagonal_mul,
          distantBlock, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply,
          Matrix.diagonal_apply_eq, ordinaryL_diag_all]
        simp only [distantNodes, distantWeights, Sum.elim_inl, Sum.elim_inr,
          one_mul, Fintype.sum_unique, Matrix.of_apply]
        rw [hminus, sub_eq_add_neg]
      · simp [ordinaryL, Matrix.diagonal_mul, distantBlock, distantNodes, distantWeights, hij]
    | inr j =>
      simp [ordinaryL, Matrix.diagonal_mul, distantBlock, distantNodes, distantWeights, hminus]
  | inr i =>
    cases j with
    | inl j =>
      simp [ordinaryL, Matrix.diagonal_mul, distantBlock, distantNodes, distantWeights, hplus]
    | inr j =>
      obtain rfl : j = i := Subsingleton.elim _ _
      rw [ordinaryL_diag_all, Fintype.sum_sum_type, Matrix.diagonal_mul,
        distantBlock, Matrix.fromBlocks_apply₂₂]
      simp only [distantNodes, Sum.elim_inr, Sum.elim_inl, sub_self, _root_.inv_zero,
        Finset.sum_const_zero, add_zero, zero_add, distantWeights, hplus, Finset.mul_sum, Matrix.of_apply]

theorem physical_distantBlock (c : ι → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hv : ∀ i, 1 - t*c i ≠ 0) :
    physicalK (distantNodes c t) =
      diagonal (distantWeights (fun _ => 1) t) * distantBlock (physicalK c) c 1 t := by
  rw [physicalK, ordinary_distantBlock c ht hv]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.add_apply, Matrix.diagonal_mul, distantBlock, Matrix.fromBlocks_apply₁₁,
        Matrix.sub_apply, distantWeights, Sum.elim_inl, one_mul, physicalK]
      by_cases h : i = j <;> simp [distantNodes, h, Matrix.diagonal, sub_add_eq_add_sub]
    | inr j =>
      rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ (Sum.inl_ne_inr : Sum.inl i ≠ Sum.inr j), add_zero,
        Matrix.diagonal_mul, Matrix.diagonal_mul]
      rfl
  | inr i =>
    cases j with
    | inl j =>
      rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ (Sum.inr_ne_inl : Sum.inr i ≠ Sum.inl j), add_zero,
        Matrix.diagonal_mul, Matrix.diagonal_mul]
      rfl
    | inr j =>
      have hj : j = i := Subsingleton.elim _ _
      subst j
      simp [Matrix.diagonal_mul, distantBlock, distantNodes, distantWeights, mul_add, add_comm]

theorem distantBlock_zero (A : Matrix ι ι ℝ) (c : ι → ℝ) (g : ℝ) :
    distantBlock A c g 0 =
      fromBlocks A 0 (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => g + (Fintype.card ι : ℝ)) := by
  simp [distantBlock, distantV, Matrix.diagonal_zero]
  rfl

theorem distantBlock_continuousAt_zero (A : Matrix ι ι ℝ) (c : ι → ℝ) (g : ℝ) :
    ContinuousAt (distantBlock A c g) 0 := by
  have hv (i : ι) : ContinuousAt (fun t : ℝ => distantV c t i) 0 :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀ (by simp)
  have ht (i : ι) : ContinuousAt (fun t : ℝ => t * distantV c t i) 0 := continuousAt_id.mul (hv i)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases he : i = j
      · subst j
        have hh := (continuousAt_const : ContinuousAt (fun _ : ℝ => A i i) 0).sub (ht i)
        have hfun : ((fun _ : ℝ => A i i) - fun t => t * distantV c t i) =
            (fun t => A i i - t * distantV c t i) := by funext t; rfl
        rw [hfun] at hh
        simpa [distantBlock, Matrix.sub_apply] using hh
      · simpa [distantBlock, Matrix.sub_apply, Matrix.diagonal, he] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => A i j) 0)
    | inr j => exact (ht i).neg
  | inr i =>
    cases j with
    | inl j => exact hv j
    | inr j =>
      simp only [distantBlock, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      exact continuousAt_const.add (tendsto_finsetSum _ (fun k _ => (hv k).tendsto))

theorem scaled_distantBlock (A : Matrix ι ι ℝ) (c d : ι → ℝ) (g t b : ℝ) (ht : t ≠ 0) :
    diagonal (distantWeights d (b/t)) *
        (diagonal (distantWeights (fun _ => 1) t) * distantBlock A c g t) =
      diagonal (distantWeights d b) * distantBlock A c g t := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have H : (fun i => distantWeights d (b/t) i * distantWeights (fun _ => 1) t i) =
      distantWeights d b := by
    funext i
    cases i <;> simp [distantWeights, div_mul_cancel₀ b ht]
  rw [H]

#print axioms IE28.ordinary_distantBlock
#print axioms IE28.physical_distantBlock
#print axioms IE28.distantBlock_continuousAt_zero
#print axioms IE28.scaled_distantBlock

end
end IE28

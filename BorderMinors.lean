module

public import FarBorder
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-! Distant normalized border: exact factor for every true principal minor
at collision of the inverse-separation parameter with zero. -/
open Matrix Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def oldSlice (s : Set (ι ⊕ Unit)) : Set ι := Sum.inl ⁻¹' s
def lastSlice (s : Set (ι ⊕ Unit)) : Set Unit := Sum.inr ⁻¹' s

theorem principalMinor_empty (A : Matrix ι ι ℝ) : principalMinor A ∅ = 1 := by
  have H (s : Set ι) (hs : IsEmpty s) : principalMinor A s = 1 := by
    classical
    letI := hs
    unfold principalMinor
    exact Matrix.det_isEmpty
  exact H ∅ (by infer_instance)

theorem diagonal_principal (A : Matrix ι ι ℝ) (d : ι → ℝ) (s : Set ι) :
    principalMinor (diagonal d * A) s = (by classical exact ∏ i : s, d i.val) * principalMinor A s := by
  classical
  unfold principalMinor
  have h : (diagonal d * A).submatrix (Subtype.val : s → ι) Subtype.val =
      diagonal (fun i : s => d i.val) * (A.submatrix Subtype.val Subtype.val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

theorem distant_minor_at_zero (A : Matrix ι ι ℝ) (c : ι → ℝ) (g : ℝ) (s : Set (ι ⊕ Unit)) :
    principalMinor (distantBlock A c g 0) s =
      principalMinor A (oldSlice s) *
        (by classical exact if Sum.inr () ∈ s then g + (Fintype.card ι : ℝ) else 1) := by
  classical
  rw [distantBlock_zero]
  unfold principalMinor
  let e : s ≃ oldSlice s ⊕ lastSlice s := Equiv.subtypeSum
  let B : Matrix s s ℝ := (fromBlocks A 0 (fun _ _ => 1)
    (fun _ _ => g + (Fintype.card ι : ℝ))).submatrix Subtype.val Subtype.val
  let C : Matrix (oldSlice s) (oldSlice s) ℝ := A.submatrix Subtype.val Subtype.val
  let D : Matrix (lastSlice s) (lastSlice s) ℝ := fun _ _ => g + (Fintype.card ι : ℝ)
  let E : Matrix (lastSlice s) (oldSlice s) ℝ := fun _ _ => 1
  have h : B.submatrix e.symm e.symm = fromBlocks C 0 E D := by
    ext i j
    cases i <;> cases j <;> rfl
  change B.det = C.det * _
  rw [← Matrix.det_submatrix_equiv_self e.symm B, h, Matrix.det_fromBlocks_zero₁₂]
  congr 1
  by_cases hs : Sum.inr () ∈ s
  · rw [if_pos hs, Matrix.det_eq_elem_of_subsingleton D (⟨(), hs⟩ : lastSlice s)]
  · letI : IsEmpty (lastSlice s) := ⟨fun i => hs (by
      have hi := i.property
      change Sum.inr i.val ∈ s at hi
      exact (Subsingleton.elim i.val ()) ▸ hi)⟩
    rw [if_neg hs, Matrix.det_isEmpty]

theorem continuous_principalMinor (s : Set ι) :
    Continuous (fun A : Matrix ι ι ℝ => principalMinor A s) := by
  classical
  unfold principalMinor
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_id.matrix_elem i.val j.val

theorem eventually_distant_minor (A : Matrix ι ι ℝ) (c : ι → ℝ) (g : ℝ)
    (s : Set (ι ⊕ Unit)) (ha : principalMinor A (oldSlice s) ≠ 0)
    (hg : g + (Fintype.card ι : ℝ) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, principalMinor (distantBlock A c g t) s ≠ 0 := by
  have H := (continuous_principalMinor s).continuousAt.comp (distantBlock_continuousAt_zero A c g)
  apply H.eventually_ne
  change principalMinor (distantBlock A c g 0) s ≠ 0
  rw [distant_minor_at_zero]
  split_ifs <;> exact mul_ne_zero ha (by first | exact hg | exact one_ne_zero)

theorem eventually_K_border_full_minors (c : ι → ℝ)
    (h : ∀ s : Set ι, s.Nonempty → principalMinor (physicalK c) s ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ s : Set (ι ⊕ Unit), principalMinor (distantBlock (physicalK c) c 1 t) s ≠ 0 := by
  classical
  rw [eventually_all]
  intro s
  apply eventually_distant_minor
  · by_cases hs : (oldSlice s).Nonempty
    · exact h _ hs
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, principalMinor_empty]
      exact one_ne_zero
  · positivity

#print axioms IE28.distant_minor_at_zero
#print axioms IE28.eventually_K_border_full_minors

end
end IE28

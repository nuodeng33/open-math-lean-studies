module

public import TR03.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-coordinate orthogonal path exchanging two diagonal entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {l : ι → ℝ} {k : ℕ}

private def column (i j : ι) (t : ℝ) (z : ι) : ι → ℝ :=
  if z = i then Pi.single i (Real.cos t) + Pi.single j (Real.sin t)
  else if z = j then Pi.single j (Real.cos t) + Pi.single i (-Real.sin t)
  else Pi.single z 1

private theorem ortho_column (hij : i ≠ j) (t : ℝ) (a b : ι) :
    column i j t a ⬝ᵥ column i j t b = (1 : Sq ι) a b := by
  have h := Real.sin_sq_add_cos_sq t
  by_cases ai : a = i
  · subst a
    by_cases bi : b = i
    · subst b
      simp [column,hij,hij.symm]
      nlinarith
    by_cases bj : b = j
    · subst b
      simp [column,hij,hij.symm]
      ring
    simp [column,bi,bj,Ne.symm bi]
  by_cases aj : a = j
  · subst a
    by_cases bi : b = i
    · subst b
      simp [column,hij,hij.symm]
      ring
    by_cases bj : b = j
    · subst b
      simp [column,hij,hij.symm]
      nlinarith
    simp [column,ai,bi,bj,Ne.symm bj]
  by_cases bi : b = i
  · subst b
    simp [column,ai,aj]
  by_cases bj : b = j
  · subst b
    simp [column,ai,aj,hij.symm]
  simp [column,ai,aj,bi,bj,Matrix.one_apply,Pi.single_apply,eq_comm]

private def plane (hij : i ≠ j) (t : ℝ) : Ortho ι := by
  refine ⟨Matrix.of fun x z => column i j t z x,
    (mem_orthogonalGroup_iff' _ _).mpr ?_⟩
  ext a b
  exact ortho_column hij t a b


private theorem continuous_plane (hij : i ≠ j) : Continuous fun t => (plane hij t).val := by
  apply continuous_matrix
  intro x z
  change Continuous (fun t => column i j t z x)
  unfold column
  split_ifs <;> simp only [Pi.add_apply,Pi.single_apply] <;> split_ifs <;> fun_prop

private theorem turned (l : ι → ℝ) (V : Ortho ι) (hij : i ≠ j) (t : ℝ) (z y : ι)
    (h : column i j t z = Pi.single y 1) :
    gram l (V * plane hij t) z z = gram l V y y := by
  let W := (plane hij t).val
  have hw : W.col z = Pi.single y 1 := h
  change ((V.val * W)ᵀ * diagonal l * (V.val * W)) z z = _
  rw [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc V.valᵀ,
    ← Matrix.mul_assoc _ V.val W]
  change (Wᵀ * (gram l V * W)) z z = _
  change W.col z ⬝ᵥ (gram l V *ᵥ W.col z) = _
  rw [hw,Matrix.mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem balance (l : ι → ℝ) (V : Ortho ι) (hij : i ≠ j)
    {c : ℝ} (hi : gram l V i i ≤ c) (hj : c ≤ gram l V j j) :
    ∃ W : Ortho ι, gram l W i i = c ∧
      ∀ z, z ≠ i → z ≠ j → gram l W z z = gram l V z z := by
  let f (t : ℝ) := gram l (V * plane hij t) i i
  have hc : Continuous f := by
    have hm : Continuous fun t => (V * plane hij t).val :=
      continuous_const.matrix_mul (continuous_plane hij)
    exact ((hm.matrix_transpose.matrix_mul continuous_const).matrix_mul hm).matrix_elem _ _
  have h₀ : f 0 ≤ c := (turned l V hij 0 i i (by simp [column])).le.trans hi
  have h₁ : c ≤ f (Real.pi/2) :=
    hj.trans_eq (turned l V hij (Real.pi/2) i j (by simp [column])).symm
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi/2)
    hc.continuousOn (show c ∈ Set.Icc (f 0) (f (Real.pi/2)) from ⟨h₀,h₁⟩)
  refine ⟨V * plane hij t,ht,fun z hz hz' => turned l V hij t z z ?_⟩
  simp [column,hz,hz']

end TR03.Clip

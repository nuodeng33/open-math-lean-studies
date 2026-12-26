module

public import RA18.SparseCliqueBound
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the slack of all r+1 rows at once. The deleted slacks
become the identity minus a rank-one form. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Clique
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {T : Finset ι}

def Floor (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι) : Prop :=
  ∀ i ∈ T, ∀ x : Fin r → ℝ, ((A *ᵥ x) i)^2 ≤ gap A w T x

theorem floor_pos (hT : T.Nonempty) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (hf : Floor A w T) {x : Fin r → ℝ} (hx : x ≠ 0) :
    0 < gap A w T x := by
  obtain ⟨i,hi⟩ := hT
  by_contra! hn
  have hz (j) (hj : j ∈ T) : ((A *ᵥ x) j)^2 = 0 :=
    le_antisymm ((hf j hj x).trans hn) (sq_nonneg _)
  have he := (sq_nonneg _).trans (hf i hi x)
  rw [gap,sum_eq_zero hz] at he
  linarith only [he,cost_pos ha hw hx]

private def slack [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι) :=
  Aᵀ * diagonal (fun i => (if i ∈ T then 1 else 0)-w i) * A

private theorem slack_eval [DecidableEq ι] (A : Matrix ι (Fin r) ℝ)
    (w : ι → ℝ) (T : Finset ι) (x : Fin r → ℝ) :
    x ⬝ᵥ (slack A w T *ᵥ x) = gap A w T x := by
  rw [slack,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold gap cost dotProduct
  simp_rw [mulVec_diagonal]
  have he (i) : (A *ᵥ x) i * (((if i ∈ T then (1:ℝ) else 0)-w i) * (A *ᵥ x) i) =
      (if i ∈ T then ((A *ᵥ x) i)^2 else 0) - w i*((A *ᵥ x) i)^2 := by
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem slack_pos [DecidableEq ι] (hT : T.Nonempty) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (hf : Floor A w T) : (slack A w T).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · simp [slack,Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc]
  intro x hx
  rw [star_trivial,slack_eval]
  exact floor_pos hT ha hw hf hx

open scoped MatrixOrder in
private theorem root [DecidableEq ι] (hM : (slack A w T).PosDef) :
    ∃ B : Frame r r, IsUnit B ∧ Bᵀ * slack A w T * B = 1 := by
  let G := slack A w T
  let C := CFC.sqrt G
  have hc : C*C=G := CFC.sqrt_mul_sqrt_self G hM.posSemidef.nonneg
  have hs : Cᵀ=C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hu : IsUnit C := isUnit_of_mul_isUnit_left (y := C) (by rw [hc];exact hM.isUnit)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine ⟨C⁻¹,isUnit_nonsing_inv_iff.mpr hu,?_⟩
  change C⁻¹ᵀ * G * C⁻¹ = 1
  rw [transpose_nonsing_inv,hs,← hc,← Matrix.mul_assoc,nonsing_inv_mul _ hd,one_mul,
    mul_nonsing_inv _ hd]

private theorem right_gap (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι)
    (B : Frame r r) (x : Fin r → ℝ) : gap (A * B) w T x = gap A w T (B *ᵥ x) := by
  simp only [gap,cost,mulVec_mulVec]

theorem normalize (hT : T.Nonempty) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (hf : Floor A w T) (ho : Obstructed A w) :
    ∃ C : Matrix ι (Fin r) ℝ, Function.Injective C.mulVec ∧ Floor C w T ∧
      Obstructed C w ∧ ∀ x, gap C w T x = sq x := by
  classical
  obtain ⟨B,hu,he⟩ := root (slack_pos hT ha hw hf)
  refine ⟨A*B,?_,?_,?_,?_⟩
  · intro x y h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact mulVec_injective_of_isUnit hu (ha h)
  · intro i hi x
    rw [right_gap,← mulVec_mulVec]
    exact hf i hi _
  · intro S hs
    obtain ⟨x,hx,hg⟩ := ho S hs
    obtain ⟨y,hy⟩ := mulVec_surjective_iff_isUnit.mpr hu x
    change B *ᵥ y = x at hy
    refine ⟨y,fun hz => hx (by rw [← hy,hz,mulVec_zero]),?_⟩
    rwa [right_gap,hy]
  intro x
  rw [right_gap,← slack_eval,sq_dot,← vecMul_transpose,← dotProduct_mulVec,
    vecMul_transpose,mulVec_mulVec,mulVec_mulVec,he,one_mulVec]

end RA18.Weight.Clique

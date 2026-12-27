module

public import RA18.SparseSaturatedKernel
public import RA18.SparseRequiredJoint
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral split between a nonpositive subspace and a strictly positive one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

private theorem diagonalized (H : Frame r r) (h : H.IsHermitian) :
    ∃ (U : Frame r r) (d : Fin r → ℝ), Uᵀ * U = 1 ∧ Uᵀ * H * U = diagonal d := by
  let U := h.eigenvectorUnitary
  have hu : U.valᵀ * U.val = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  have he : H = U.val * diagonal h.eigenvalues * U.valᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.spectral_theorem
  refine ⟨U.val,h.eigenvalues,hu,?_⟩
  conv_lhs => arg 1;arg 2;rw [he]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]

private theorem block {U H : Frame r r} {d : Fin r → ℝ}
    (hu : Uᵀ * U = 1) (he : Uᵀ * H * U = diagonal d) (S : Finset (Fin r)) :
    ∃ (B : Frame r S.card) (f : Fin S.card → ↥S), Function.Injective B.mulVec ∧
      ∀ x, (B *ᵥ x) ⬝ᵥ (H *ᵥ (B *ᵥ x)) = ∑ i, d (f i).val * (x i)^2 := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e := fun i => (f i).val
  have hi : Function.Injective e := Subtype.val_injective.comp f.injective
  let B := U.submatrix id e
  have ht : Bᵀ = Uᵀ.submatrix e id := rfl
  have hb : Bᵀ * B = 1 := by
    rw [ht,show B = U.submatrix id e from rfl,← submatrix_mul _ _ _ _ _ Function.bijective_id,
      hu,submatrix_one _ hi]
  have hh : Bᵀ * H * B = diagonal (d ∘ e) := by
    have hm : Bᵀ * H = (Uᵀ * H).submatrix e id := by
      rw [ht,submatrix_mul _ _ e id id Function.bijective_id,submatrix_id_id H]
    rw [hm,show B = U.submatrix id e from rfl,← submatrix_mul _ _ _ _ _ Function.bijective_id,
      he,submatrix_diagonal _ _ hi]
  refine ⟨B,f,?_,fun x => ?_⟩
  · intro x y h
    simpa only [mulVec_mulVec,hb,one_mulVec] using congrArg Bᵀ.mulVec h
  rw [show (B *ᵥ x) ⬝ᵥ (H *ᵥ (B *ᵥ x)) = x ⬝ᵥ ((Bᵀ * H * B) *ᵥ x) by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x Bᵀ,vecMul_transpose],hh]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  change x i * (d (f i).val * x i) = _
  ring

theorem split [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι) :
    ∃ (m k : ℕ) (U : Frame r m) (V : Frame r k), m+k=r ∧ Function.Injective U.mulVec ∧
      Function.Injective V.mulVec ∧ (∀ z, gap A w T (U *ᵥ z) ≤ 0) ∧
      ∀ z, z ≠ 0 → 0 < gap A w T (V *ᵥ z) := by
  have hs : (Saturated.slack A w T).IsHermitian := by
    simp [Saturated.slack,Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc]
  obtain ⟨Y,d,hu,he⟩ := diagonalized _ hs
  let S := univ.filter fun j => d j ≤ 0
  obtain ⟨U,f,hU,h₁⟩ := block hu he S
  obtain ⟨V,g,hV,h₂⟩ := block hu he Sᶜ
  refine ⟨_,_,U,V,by rw [card_add_card_compl,Fintype.card_fin],hU,hV,fun z => ?_,fun z hz => ?_⟩
  · rw [← Saturated.slack_eval,h₁]
    exact sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg
      (mem_filter.mp (f j).property).2 (sq_nonneg _)
  have hp (i) : 0 < d (g i).val :=
    lt_of_not_ge fun h => (mem_compl.mp (g i).property) (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [← Saturated.slack_eval,h₂]
  exact (mul_pos (hp i) (sq_pos_of_ne_zero hi)).trans_le (single_le_sum
    (f := fun j => d (g j).val * (z j)^2)
    (fun j _ => mul_nonneg (hp j).le (sq_nonneg _)) (mem_univ i))

end RA18.Weight.Universal

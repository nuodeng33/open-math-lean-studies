module

public import TR03.HardFrame
public import TR03.Private
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed coordinate subspace can be moved to any full column space. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gram_inj (l t : ι → ℝ) (V : Ortho ι) (h : gram l V = gram t V) : l = t := by
  have he (u : ι → ℝ) : V.val * gram u V * V.valᵀ = diagonal u := by
    rw [gram,← Matrix.mul_assoc,← Matrix.mul_assoc,orth',Matrix.one_mul,
      Matrix.mul_assoc,orth',Matrix.mul_one]
  have ht := congrArg (fun X => V.val * X * V.valᵀ) h
  rw [he,he] at ht
  exact diagonal_injective ht

theorem projection_gram {P : Sq ι} (hp : Projection P) :
    ∃ (V : Ortho ι) (S : Finset ι), gram (mask S) V = P ∧ (S.card : ℝ) = P.trace := by
  classical
  obtain ⟨V,hV⟩ := real_diag hp.psd.isHermitian
  let u := hp.psd.isHermitian.eigenvalues
  have he : (fun i => u i * u i) = u :=
    gram_inj _ _ V (by rw [← gram_product,show gram u V = P from hV,hp.idem])
  let S := univ.filter (fun i => u i = 1)
  have hs : mask S = u := by
    funext i
    have hi := congrFun he i
    change u i * u i = u i at hi
    rcases mul_eq_zero.mp (show u i * (u i - 1) = 0 by linarith only [hi]) with h | h
    · simp [mask,S,h]
    simp [mask,S,sub_eq_zero.mp h]
  refine ⟨V,S,hs ▸ hV,?_⟩
  rw [← hV,gram_trace]
  change _ = ∑ i, u i
  rw [← hs]
  simp [mask]

theorem inverse_val (V : Ortho ι) : (V⁻¹).val = V.valᵀ := by
  change star V.val = _
  rw [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]

theorem axis {S I : Finset ι} (e : Equiv.Perm ι) (he : ∀ i ∈ I, e i ∈ S) :
    diagonal (mask S) * ((permute e).val * inc I) = (permute e).val * inc I := by
  rw [right_inc]
  ext i j
  rw [diagonal_mul]
  by_cases hh : i = e j.val
  · rw [show mask S i = 1 by simp [mask,hh,he _ j.property],one_mul]
  simp [permute,hh]

theorem align {P : Sq ι} (hp : Projection P) (I : Finset ι)
    (ht : P.trace = (I.card:ℝ)) : ∃ W : Ortho ι, P * (W.val * inc I) = W.val * inc I := by
  obtain ⟨V,S,hV,hs⟩ := projection_gram hp
  obtain ⟨e,he⟩ := permute_sets I S (by exact_mod_cast (hs.trans ht).symm)
  refine ⟨V⁻¹ * permute e,?_⟩
  change P * ((V⁻¹).val * (permute e).val * inc I) = (V⁻¹).val * (permute e).val * inc I
  rw [inverse_val,← hV,gram]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.val,orth',Matrix.one_mul,axis e he]

theorem orient {G : Matrix ι κ ℝ} (hg : Function.Injective G.mulVec) (I : Finset ι)
    (hc : Fintype.card κ = I.card) :
    ∃ (W : Ortho ι) (T : Matrix κ I ℝ), G * T = W.val * inc I := by
  have hy : (Gᵀ * Gᵀᵀ).PosDef := by
    simpa only [transpose_transpose,conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self G hg
  obtain ⟨W,hW⟩ := align (row_projection hy) I (by rw [row_trace hy,hc])
  refine ⟨W,(Gᵀ * G)⁻¹ * Gᵀ * (W.val * inc I),?_⟩
  rw [rowProj,lift,transpose_transpose] at hW
  simp only [Matrix.mul_assoc] at hW ⊢
  exact hW

end TR03.Hard

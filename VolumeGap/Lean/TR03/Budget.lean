module

public import TR03.Balanced
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spectral coordinates for a trace budget after a low-rank update.
The weights below are fractional and need no sorting. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A B : Sq ι} {l : ι → ℝ} {k : ℕ}

theorem real_diag (h : A.IsHermitian) :
    ∃ V : Ortho ι, gram h.eigenvalues V = A := by
  let U := h.eigenvectorUnitary
  have hu : U.valᵀ * U.val = 1 := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  refine ⟨⟨U.valᵀ,(mem_orthogonalGroup_iff _ _).mpr
    (by rw [transpose_transpose]; exact hu)⟩,?_⟩
  change U.valᵀᵀ * diagonal h.eigenvalues * U.valᵀ = _
  rw [transpose_transpose]
  symm
  simpa only [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
    h.spectral_theorem

theorem gram_trace (l : ι → ℝ) (V : Ortho ι) :
    (gram l V).trace = ∑ i, l i := by
  rw [gram,trace_mul_cycle,orth',Matrix.one_mul,trace_diagonal]

theorem gram_product (l s : ι → ℝ) (V : Ortho ι) :
    gram l V * gram s V = gram (fun i => l i * s i) V := by
  simp only [gram,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.val,orth',Matrix.one_mul,← Matrix.mul_assoc (diagonal l),
    diagonal_mul_diagonal]

theorem gram_const (V : Ortho ι) : gram (fun _ => 1) V = 1 := by
  rw [gram,diagonal_one,Matrix.mul_one,orth]

theorem support_projector (h : B.IsHermitian) :
    ∃ Q : Sq ι, Projection Q ∧ Q*B = B ∧ Q.trace = (B.rank : ℝ) := by
  classical
  obtain ⟨V,hV⟩ := real_diag h
  let s := fun i => if h.eigenvalues i ≠ 0 then (1:ℝ) else 0
  refine ⟨gram s V,⟨?_,?_⟩,?_,?_⟩
  · rw [gram,transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
  · have hs : (fun i => s i * s i) = s := by ext i; dsimp [s]; split <;> simp
    rw [gram_product,hs]
  · have he : (fun i => s i * h.eigenvalues i) = h.eigenvalues := by
      ext i
      by_cases hi : h.eigenvalues i = 0 <;> simp [s,hi]
    rw [← hV,gram_product,he]
  rw [gram_trace,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  exact sum_boole _ _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem compress_psd (h : A.PosSemidef) (U : Matrix κ ι ℝ) : (U*A*Uᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same U

theorem Projection.compl {Q : Sq ι} (h : Projection Q) : Projection (1-Q) := by
  constructor
  · rw [transpose_sub,transpose_one,h.symm]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.idem,sub_self,sub_zero]

theorem projection_prices {Q : Sq ι} (V : Ortho ι) (hq : Projection Q) (l : ι → ℝ) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ 1) ∧ ∑ i, u i = Q.trace ∧
      (∑ i, (1 - u i) * l i) = ((1-Q) * gram l V).trace := by
  let U := V.val * Q * V.valᵀ
  have hp : U.PosSemidef := compress_psd hq.psd V.val
  have hp' := compress_psd hq.compl.psd V.val
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,orth'] at hp'
  refine ⟨fun i => U i i,fun _ => hp.diag_nonneg,?_,?_,?_⟩
  · intro i
    have hh := hp'.diag_nonneg (i := i)
    rw [Matrix.sub_apply,Matrix.one_apply_eq] at hh
    exact sub_nonneg.mp hh
  · change U.trace = _
    rw [show U = V.val * Q * V.valᵀ from rfl,trace_mul_cycle,orth,Matrix.one_mul]
  have hx : (Q * gram l V).trace = ∑ i, U i i * l i := by
    rw [gram,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
    simp only [Matrix.trace,diag_apply,mul_diagonal,U]
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,hx,gram_trace]
  simp only [sub_mul,one_mul,sum_sub_distrib]

theorem spectral_prices (V : Ortho ι) (hB : B.IsHermitian) (hd : (gram l V - B).PosSemidef) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ 1) ∧ ∑ i, u i = (B.rank : ℝ) ∧
      (∑ i, (1 - u i) * l i) ≤ (gram l V - B).trace := by
  obtain ⟨Q,hq,he,ht⟩ := support_projector hB
  obtain ⟨u,hu,hu',ht',hc⟩ := projection_prices V hq l
  have hh := trace_pos_prod hq.psd hd
  rw [Matrix.mul_sub,he,trace_sub,sub_nonneg] at hh
  refine ⟨u,hu,hu',ht'.trans ht,?_⟩
  rw [hc,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sub]
  exact sub_le_sub_left hh _

end TR03

module

public import LogRank.AurigaBase
public import LogRank.HaloMap

/-! Move the rotation inequality to a square diagonal frame on the singular axes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

variable {X : Matrix I J ℝ} {M : Matrix I (I × I) ℝ}

theorem rotation_chain {K : Matrix I I ℝ} (hk : Helio.Rotation K M)
    (hm : Cost M 16) : ChainBound K M 4 := by
  obtain ⟨R,hr,he⟩ := Halo.lifting K (Exchange.turn (Kᵀ * M)) (by norm_num : (0:ℝ) ≤ 8)
    hk.psd
  have hh : Cost R 8 := hr
  refine ⟨by norm_num,hm.weaken (by norm_num),Rᵀ,?_,(hh.transp
    (by norm_num)).weaken (by norm_num)⟩
  ext i j
  have h := congrFun (he i) j
  simpa only [mulVec,dotProduct,Matrix.mul_apply,transpose_apply,mul_comm] using h.symm

theorem rotation_gram {Y : Matrix I L ℝ} (hx : Helio.Rotation X M)
    (he : Y * Yᵀ = X * Xᵀ) : Helio.Rotation Y M := by
  have ho (x : I → ℝ) : en (Yᵀ *ᵥ x) = en (Xᵀ *ᵥ x) := by
    change Moment.test Yᵀ x = Moment.test Xᵀ x
    rw [Moment.test_cov,Moment.test_cov,transpose_transpose,transpose_transpose,he]
  intro x
  have h := hx x
  rw [Helio.turn_sq] at h
  rw [Helio.turn_sq,ho]
  simpa only [ho] using h

theorem rotate_right (M : Matrix I (I × I) ℝ) (X : Matrix I J ℝ)
    (O : Matrix I I ℝ) :
    Exchange.turn (Xᵀ * M * kronecker O O) =
      Oᵀ * Exchange.turn (Xᵀ * M) * kronecker O (1 : Matrix J J ℝ) := by
  apply Exchange.triple_ext
  intro y z x
  rw [Exchange.turn_dot,← mulVec_mulVec,kron_tens]
  conv_rhs => rw [← mulVec_mulVec,kron_tens,one_mulVec,← mulVec_mulVec,
    adjoint Oᵀ,transpose_transpose,Exchange.turn_dot]

theorem rotation_changed (hx : Helio.Rotation X M) :
    let O := AxisFlow.axes X
    Helio.Rotation (Oᵀ * X) (Oᵀ * M * kronecker O O) := by
  intro O x
  have he : (Oᵀ*X)ᵀ * (Oᵀ * M * kronecker O O) = Xᵀ * M * kronecker O O := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc Xᵀ,AxisFlow.axes_left,Matrix.mul_one]
  have hO : Cost O 1 := cost_one (Helio.axis_short X)
  have hl := hO.kron (ChainBound.identity_cost J) zero_le_one
  rw [one_mul] at hl
  rw [he,rotate_right,transpose_mul,← mulVec_mulVec,transpose_mul,
    transpose_transpose,← mulVec_mulVec,transpose_mul,transpose_transpose,← mulVec_mulVec]
  exact (hl.transp zero_le_one _).trans (by rw [one_mul]; exact hx _)

def sigma (X : Matrix I J ℝ) (k : I) := √((Arc.Sharp.axis X).d k)

theorem sigma_sq (X : Matrix I J ℝ) (k : I) :
    sigma X k ^ 2 = (Arc.Sharp.axis X).d k :=
  sq_sqrt ((Arc.Sharp.axis X).nn k)

theorem sigma_gram (X : Matrix I J ℝ) :
    diagonal (sigma X) * (diagonal (sigma X))ᵀ =
    ((AxisFlow.axes X)ᵀ*X) * ((AxisFlow.axes X)ᵀ*X)ᵀ := by
  rw [diagonal_transpose,diagonal_mul_diagonal,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc X,AxisFlow.covariance_axes,
    ← Matrix.mul_assoc,AxisFlow.axes_right,Matrix.one_mul]
  congr 1
  funext k
  exact (sq _).symm.trans (sigma_sq X k)

theorem change_chain {X : Matrix (Key Z d) J ℝ}
    (hx : Helio.Rotation X (product Z d)) :
    ChainBound (diagonal (sigma X)) (changeProduct (AxisFlow.axes X)) 4 := by
  apply rotation_chain _ (changeProduct_cost (AxisFlow.axes_right_of X))
  have he : diagonal (sigma X) =
      @diagonal (Key Z d) ℝ (fun x y => Classical.propDecidable (x = y)) _ (sigma X) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he]
  exact rotation_gram (rotation_changed hx) (sigma_gram X)

end LogRank.Auriga

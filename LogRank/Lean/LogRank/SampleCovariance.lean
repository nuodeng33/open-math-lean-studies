module

public import LogRank.SampleBounds

/-! The spectral frame of a finite empirical distribution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

def covariance (w : Y → I → ℝ) (U : Finset Y) : Matrix I I ℝ :=
  Matrix.of fun i j => avg U (fun y => w y i * w y j)

omit [Fintype I] in
theorem covariance_sym (w : Y → I → ℝ) (U : Finset Y) :
    (covariance w U)ᵀ = covariance w U := by
  ext i j
  exact avg_congr fun y _ => mul_comm _ _

theorem covariance_test (w : Y → I → ℝ) (U : Finset Y) (v : I → ℝ) :
    v ⬝ᵥ covariance w U *ᵥ v = avg U (fun y => (v ⬝ᵥ w y)^2) := by
  have hh (i j : I) :
      v i * (covariance w U i j * v j) =
        avg U (fun y => (v i * w y i) * (v j * w y j)) := by
    rw [mul_comm _ (v j)]
    unfold covariance
    rw [of_apply,← avg_mul,← avg_mul]
    apply avg_congr
    intro y _
    ring
  simp only [dotProduct,mulVec,Finset.mul_sum,hh,← avg_sum]
  apply avg_congr
  intro y _
  rw [sq,Finset.sum_mul_sum]

theorem covariance_psd (w : Y → I → ℝ) (U : Finset Y) :
    (covariance w U).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,covariance_sym]
  rw [star_trivial,covariance_test]
  exact avg_nonneg fun _ _ => sq_nonneg _

theorem covariance_trace (w : Y → I → ℝ) (U : Finset Y) :
    (covariance w U).trace = avg U (fun y => w y ⬝ᵥ w y) := by
  simp only [covariance,trace,diag_apply,of_apply,dotProduct,avg_sum]

variable [DecidableEq I]

structure Spectrum (w : Y → I → ℝ) (U : Finset Y) where
  frame : Matrix I I ℝ
  val : I → ℝ
  right : frame * frameᵀ = 1
  left : frameᵀ * frame = 1
  nonneg : ∀ i, 0 ≤ val i
  diag : covariance w U = frame * diagonal val * frameᵀ

def spectrum (w : Y → I → ℝ) (U : Finset Y) : Spectrum w U :=
  Classical.choice (show Nonempty (Spectrum w U) by
    obtain ⟨O,p,h₁,h₂,h₃,h₄⟩ := Angle.decompose (covariance_psd w U)
    exact ⟨⟨O,p,h₁,h₂,h₃,h₄⟩⟩)

theorem Spectrum.total (A : Spectrum w U) (hu : U.Nonempty)
    (hw : ∀ y, w y ⬝ᵥ w y = 1) : ∑ i, A.val i = 1 := by
  have h := covariance_trace w U
  rw [A.diag,trace_mul_comm,← Matrix.mul_assoc,A.left,Matrix.one_mul,trace_diagonal] at h
  exact h.trans ((avg_congr (fun y _ => hw y)).trans (avg_const hu 1))

theorem Spectrum.ray (A : Spectrum w U) (v : I → ℝ) :
    avg U (fun y => (v ⬝ᵥ w y)^2) = ∑ i, A.val i * (v ⬝ᵥ A.frame.col i)^2 := by
  rw [← covariance_test,A.diag,← mulVec_mulVec,dotProduct_mulVec v,
    ← mulVec_transpose,transpose_mul,diagonal_transpose,← mulVec_mulVec]
  simp [dotProduct,mulVec,diagonal_apply,ite_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show (∑ j, A.frame j i * v j) = ∑ j, v j * A.frame j i from
    sum_congr rfl fun j _ => mul_comm _ _]
  ring

theorem Spectrum.coordinate (A : Spectrum w U) (i : I) :
    avg U (fun y => (A.frame.col i ⬝ᵥ w y)^2) = A.val i := by
  rw [← covariance_test,A.diag,← mulVec_mulVec,
    show A.frameᵀ *ᵥ A.frame.col i = Pi.single i 1 by
      rw [← mulVec_single_one A.frame i,mulVec_mulVec,A.left,one_mulVec],
    mulVec_single_one]
  change (A.frameᵀ * (A.frame * diagonal A.val)) i i = _
  rw [← Matrix.mul_assoc,A.left,Matrix.one_mul,diagonal_apply_eq]

end LogRank.Moment

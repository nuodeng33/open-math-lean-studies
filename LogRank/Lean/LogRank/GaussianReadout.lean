module

public import LogRank.GaussianMoments

/-! A linear readout of the points is in the range of the
Gaussian Gram matrix after weighting at a reference point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}

theorem kills (ht : 0 < t) (z : X → Z → ℝ) (x : X) (u : X → ℝ) (w : Z → ℝ)
    (hu : kernel t z *ᵥ u = 0) :
    u ⬝ᵥ target z x t (fun i => z i ⬝ᵥ w) = 0 := by
  have h := initial ht.le z x u
  dsimp only at h
  let v := (stepData z x)ᵀ *ᵥ localize z x t u
  rw [hu,dotProduct_zero] at h
  have ha : (∑ i, localize z x t u i) = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h,mul_nonneg ht.le (nn v),sq_nonneg (∑ i, localize z x t u i)]
  have hb : v = 0 := by
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith only [h,sq_nonneg (∑ i, localize z x t u i)]) ht) (nn _)
  rw [pair_target,ha,zero_mul,show (stepData z x)ᵀ *ᵥ localize z x t u = 0 from hb,
    zero_dotProduct,add_zero]

theorem solve {v : I → ℝ} (h : A.PosSemidef)
    (hu : ∀ u, A *ᵥ u = 0 → u ⬝ᵥ v = 0) : ∃ z, A *ᵥ z = v := by
  classical
  obtain ⟨R,_,he,hc⟩ := inverse_range h
  let w := v - A *ᵥ R *ᵥ v
  have hw : A *ᵥ w = 0 := by
    unfold w
    rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,hc,← Matrix.mul_assoc,he,sub_self]
  have hh : w = 0 := by
    apply dotProduct_self_eq_zero.mp
    change w ⬝ᵥ (v - A *ᵥ R *ᵥ v) = _
    rw [dotProduct_sub,hu w hw,adj h,hw,zero_dotProduct,sub_zero]
  exact ⟨R *ᵥ v,(sub_eq_zero.mp hh).symm⟩

def Fit (z : X → Z → ℝ) (t : ℝ) (F : Matrix X I ℝ) (A : X → Matrix X I ℝ) :=
  ∀ x i j, (kernel t z * A x) i j = kernel t z i x * F i j

omit [Fintype I] in
theorem fit (ht : 0 < t) {F : Matrix X I ℝ} (W : Matrix Z I ℝ)
    (hf : Matrix.of z * W = F) : ∃ A, Fit z t F A := by
  choose u hu using fun (x : X) j => solve (kernel_pos ht.le z)
    (fun v => kills ht z x v (W.col j))
  refine ⟨fun x => Matrix.of (fun i j => u x j i),fun x i j => ?_⟩
  rw [← hf]
  exact congrFun (hu x j) i

end LogRank.Angle

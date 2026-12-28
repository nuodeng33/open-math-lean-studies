module

public import LogRank.CommutatorCost

/-! Center a fit at its anchor. Positive physical degrees buy at least
the ratio of the two kernel parameters in squared cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {F : Matrix X I ℝ} {S : X → Matrix X I ℝ}

def offsetFit (z : X → Z → ℝ) (t : ℝ) (u : X → ℝ) (x : X) (f : X → ℝ) :=
  kernel t z *ᵥ u = target z x t (fun i => f i - f x)

theorem Fit.center (h : Fit z t F S) (x : X) (v : I → ℝ) :
    ∃ u, offsetFit z t u x (F *ᵥ v) ∧
      u ⬝ᵥ kernel t z *ᵥ u = v ⬝ᵥ bill z t S x *ᵥ v - ((F *ᵥ v) x)^2 := by
  classical
  let f := F *ᵥ v
  let e : X → ℝ := Pi.single x (f x)
  let w := S x *ᵥ v
  have he : kernel t z *ᵥ e = fun i => kernel t z i x * f x := by
    funext i
    simp [e,mulVec,dotProduct,Pi.single_apply]
  have hh : e ⬝ᵥ kernel t z *ᵥ w = (f x)^2 := by
    rw [show kernel t z *ᵥ w = target z x t f from h.on_vector x v]
    simp only [e,single_dotProduct,target,show kernel t z x x = 1 from g_diag _ _,one_mul,sq]
  have hh' : w ⬝ᵥ kernel t z *ᵥ e = (f x)^2 := by
    rw [he,dotProduct]
    rw [show ∑ i, w i * (kernel t z i x * f x) =
      (∑ i, localize z x t w i) * f x by
       rw [Finset.sum_mul]; apply sum_congr rfl; intro i _; unfold localize; ring]
    unfold w
    rw [h.at_anchor]
    exact (sq _).symm
  refine ⟨w-e,?_,?_⟩
  · rw [offsetFit,mulVec_sub,he,show kernel t z *ᵥ w = target z x t f from h.on_vector x v]
    funext i
    simp only [Pi.sub_apply,target,mul_sub,f]
  have ee : e ⬝ᵥ kernel t z *ᵥ e = (f x)^2 := by
    rw [he]
    simp only [e,single_dotProduct,show kernel t z x x = 1 from g_diag _ _,one_mul,sq]
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hh,hh',ee,sub_self,sub_zero,
    on_bill]

end LogRank.Angle

import FirstPoleTiedCentralSlope
import FirstPoleTiedCentralMap

/-! Solve for the two common displacement parameters using one nonzero pivot and the three compatible minors. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [Field K] [CharP K 31]

def corrected (z : State K) (β ℓ : K) (i : Fin 3) :=
  162*(z.ev (intercept (lowRow i))+β*z.ev (colX i)+ℓ*z.ev (colM i))-
    z.ev I5*z.ev (colB i)-z.ev I6*z.ev (colD i)

structure Limit (z : State K) (β ℓ : K) : Prop where
  origin : z.ev I0=0
  vanish : ∀ i,z.ev (slope (lowRow i))=0
  x : z.w 5=0
  left : z.w 9=0
  right : z.w 10=0
  disp : z.w 7=2*z.w 6
  fourth : z.ev I4-3240*z.w 0*β=0
  seventh : z.ev I7-1620*z.N*β=0
  last : ∀ i,corrected z β ℓ i=0

theorem solve {z : State K} (r : Region z) {n : K} (rel : Relations z n)
    (van : ∀ j,z.ev (slope j)=0) : ∃ β ℓ,Limit z β ℓ := by
  obtain ⟨x,s,t⟩ := shifts r rel.base van
  obtain ⟨i,hi⟩ := nondegenerate r rel.base van
  have u : z.w 7=2*z.w 6 := by
    have h := split_row z i
    simp only [van,rel.quo,x,s,t,zero_mul,zero_add,add_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hi)
  let β := n/3240
  let ℓ := (-z.comp n i/z.ev (colM i))/3240
  have b : β*3240=n := div_mul_cancel₀ _ product_coefficient
  have l : ℓ*3240*z.ev (colM i)= -z.comp n i := by
    rw [show ℓ*3240= -z.comp n i/z.ev (colM i) from div_mul_cancel₀ _ product_coefficient]
    exact div_mul_cancel₀ _ hi
  refine ⟨β,ℓ,rel.base,(fun j => van (lowRow j)),x,s,t,u,?_,?_,?_⟩
  · linear_combination rel.fourth-z.w 0*b
  · have ht : (2:K)≠0 := nonzero 2 (by decide)
    refine (mul_eq_zero.mp (show (2:K)*(z.ev I7-1620*z.N*β)=0 from ?_)).resolve_left ht
    linear_combination rel.seventh-z.N*b
  intro j
  have g : z.comp n j+ℓ*3240*z.ev (colM j)=0 := by
    refine (mul_eq_zero.mp (show z.ev (colM i)*(z.comp n j+ℓ*3240*z.ev (colM j))=0 from ?_)).resolve_left hi
    linear_combination rel.minors j i+z.ev (colM j)*l
  have ht : (20:K)≠0 := nonzero 20 (by decide)
  refine (mul_eq_zero.mp (show (20:K)*corrected z β ℓ j=0 from ?_)).resolve_left ht
  unfold corrected
  unfold State.comp at g
  linear_combination g+z.ev (colX j)*b

#print axioms solve
end
end MultiplicationBudget.BReflection.Balanced.Compensated

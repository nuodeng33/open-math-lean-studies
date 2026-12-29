module

public import LogRank.RootPriceBasis

/-! Both Gram moments of the test vector use the original column law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootPrice

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw
variable {t c s ε δ l : ℝ}

variable [Fintype I] [Fintype U] [Fintype Y]
  {a : I → ℝ} {b : Matrix Y I ℝ} {P : Matrix I U ℝ}

def frame (P : Matrix I U ℝ) (v : I → ℝ) (k : U) :=
  ∑ i, v i * P i k

def imageVec (a : I → ℝ) (P : Matrix I U ℝ) (v : I → ℝ) :=
  frame P (fun i => v i * a i)

theorem frame_dot (v : I → ℝ) (w : U → ℝ) :
    frame P v ⬝ᵥ w = ∑ i, v i * (P i ⬝ᵥ w) := by
  simp only [frame,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem image_dot (v : I → ℝ) (w : U → ℝ) :
    imageVec a P v ⬝ᵥ w = ∑ i, v i * (a i * (P i ⬝ᵥ w)) := by
  simp only [imageVec,frame_dot,mul_assoc]

theorem Aligned.target (h : Aligned a b) (P : Matrix I U ℝ) :
    mean (fun y => frame P (b y) ⬝ᵥ imageVec a P (b y)) = energy a P := by
  rw [energy]
  unfold dotProduct
  rw [sum_out]
  simp_rw [frame,imageVec,frame,mul_assoc,h.product]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem Aligned.first (h : Aligned a b) (P : Matrix I U ℝ) :
    mean (fun y => frame P (b y) ⬝ᵥ frame P (b y)) = first a P := by
  unfold RootPrice.first dotProduct
  rw [sum_out]
  simp_rw [frame,h.product]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

theorem Aligned.second (h : Aligned a b) (P : Matrix I U ℝ) :
    mean (fun y => ∑ i, a i * (frame P (b y) ⬝ᵥ P i)^2) = second a P := by
  rw [sum_out,RootPrice.second]
  apply sum_congr rfl
  intro i _
  rw [times]
  simp_rw [frame_dot,pow_two,h.product]
  simp only [dotProduct_comm (P i)]

end LogRank.RootPrice

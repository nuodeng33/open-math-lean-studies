module

public import LogRank.ForkFrame
public import LogRank.ForkTest

/-! Parseval normalization and the tested identity in the character basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix
open scoped Classical
open LogRank.Spread

variable {G L D : Type} [Fintype G] [AddCommGroup G]

private theorem pair_transform (W : Frame G) (f : G → L → ℝ) (v : G → ℝ) (l : L) :
    (∑ z, fourier W f z l * v z) =
      (Fintype.card G:ℝ)⁻¹ * ∑ y, f y l * ∑ z, v z * W.char z y := by
  simp only [fourier,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem character_sum (W : Frame G) (f : G → L → ℝ) (y : G) (l : L) :
    ∑ z, fourier W f z l * W.char z y = f y l := by
  have hc (x : G) : (∑ z, W.char z y * W.char z x) =
      if y = x then (Fintype.card G : ℝ) else 0 := by
    rw [← W.gram]
    exact sum_congr rfl fun z _ => congrArg₂ (· * ·) (W.symm z y) (W.symm z x)
  rw [pair_transform W f (fun z => W.char z y) l]
  have hp : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [hc,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [mul_comm (f y l),inv_mul_cancel_left₀ hp]

theorem parseval [Fintype L] (W : Frame G) (f : G → L → ℝ) :
    (∑ z, fourier W f z ⬝ᵥ fourier W f z) =
      (Fintype.card G:ℝ)⁻¹ * ∑ g, f g ⬝ᵥ f g := by
  simp only [dotProduct]
  rw [sum_comm,sum_comm (s := (univ : Finset G)),Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  rw [pair_transform W f (fun z => fourier W f z l) l]
  simp only [character_sum]

theorem pull [Fintype D] (W : Frame G) (p : Law G) (Q : Matrix D (G × L) ℝ)
    (c : G → D → ℝ) (f : G → L → ℝ)
    (he : ∀ g x l, (Qᵀ *ᵥ c g) (x,l) = (Real.sqrt (p.val x) * W.char x g) * f g l)
    (z x : G) (l : L) :
    (Qᵀ *ᵥ fourier W c z) (x,l) = Real.sqrt (p.val x) * fourier W f (z+x) l := by
  calc
    _ = (Fintype.card G:ℝ)⁻¹ * ∑ g, W.char z g * (Qᵀ *ᵥ c g) (x,l) := by
      simp only [fourier,mulVec,dotProduct,Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [he,fourier,W.mult,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end LogRank.Fork

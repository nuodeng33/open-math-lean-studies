import ScopeLift

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

variable (t : I → ℝ)

def frameSum (A : Matrix I I ℝ) := ∑ i, t i * A i i

def plane : Submodule ℝ (Matrix I I ℝ) where
  carrier := {X | X.transpose = X ∧ frameSum t X = 0}
  zero_mem' := ⟨transpose_zero,by simp [frameSum]⟩
  add_mem' := by
    rintro x y ⟨hx,hs⟩ ⟨hy,ht⟩
    refine ⟨by rw [transpose_add,hx,hy],?_⟩
    simp only [frameSum,Matrix.add_apply,mul_add,sum_add_distrib]
    change frameSum t x + frameSum t y = 0
    rw [hs,ht,zero_add]
  smul_mem' := by
    rintro c x ⟨hx,hs⟩
    refine ⟨by rw [transpose_smul,hx],?_⟩
    simp only [frameSum,Matrix.smul_apply,smul_eq_mul,mul_left_comm (t _ ) c,← mul_sum]
    exact mul_eq_zero_of_right c hs

theorem unitPlane [DecidableEq I] (ht : ∑ i, t i = 0) : 1 ∈ plane t :=
  ⟨transpose_one,by simpa [frameSum] using ht⟩

theorem misses [DecidableEq I] (i : I) (ht : ∀ i, |t i| = 1) : ¬covers (plane t) := by
  intro h
  have hx := (h (single i i 1) (by simp)).2
  have h0 : t i = 0 := by simpa [frameSum,single_apply] using hx
  have hn := ht i
  rw [h0,abs_zero] at hn
  exact zero_ne_one hn

theorem bounded (ht : ∀ i, |t i| = 1) (hx : x ⬝ᵥ x = 1) :
    |frameSum t (vecMulVec x x)| ≤ 1 := by
  calc
    _ ≤ ∑ i, |t i * (vecMulVec x x) i i| := Finset.abs_sum_le_sum_abs _ _
    _ = x ⬝ᵥ x := by
      apply sum_congr rfl
      intro i _
      rw [abs_mul,ht,one_mul,vecMulVec_apply,abs_of_nonneg (mul_self_nonneg _)]
    _ = 1 := hx

variable [DecidableEq I]
theorem readD (ht : ∀ i, |t i| = 1) :
    frameSum t (diagonal t) = (Fintype.card I : ℝ) := by
  have h : ∀ i, t i * t i = 1 := by
    intro i
    rw [←sq,←sq_abs,ht,one_pow]
  simp [frameSum,h]

theorem correct [Nonempty I] (ht : ∀ i, |t i| = 1) (hs : A.transpose = A) :
    A - (frameSum t A / (Fintype.card I : ℝ)) • diagonal t ∈ plane t := by
  let r := frameSum t A / (Fintype.card I : ℝ)
  refine ⟨by rw [transpose_sub,transpose_smul,diagonal_transpose,hs],?_⟩
  change frameSum t (A - r • diagonal t) = 0
  have he : frameSum t (A - r • diagonal t) = frameSum t A - r * frameSum t (diagonal t) := by
    simp only [frameSum,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      mul_sub,sum_sub_distrib,mul_left_comm (t _) r,← mul_sum]
  rw [he,readD t ht,show r = frameSum t A / (Fintype.card I : ℝ) from rfl,div_mul_cancel₀ _ (by positivity),sub_self]

end
end SignedBlocks

module

public import LogRank.StatePickLeak

/-! Keep the complete polynomial identities. The part of the Gram matrix left out of the entropy estimate supplies the error factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable [Fintype I] {P : X → Finset Y} {K : Matrix X X ℝ} {R : Matrix X I ℝ}

theorem form {v : X → ℝ} (z : Matrix X Z ℝ) :
    (zᵀ *ᵥ v) ⬝ᵥ (zᵀ *ᵥ v) = v ⬝ᵥ (z*zᵀ) *ᵥ v := by
  rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,dotProduct_comm]

omit [Fintype Y] in
theorem gram (he : z*zᵀ + R*Rᵀ = K) (ht : 0 ≤ t)
    (hr : ∀ i, t*((R*Rᵀ) i i) ≤ 1/16)
    (hp : ∀ x y, y ∈ P x → ∃ v : X → ℝ, v ⬝ᵥ K *ᵥ v ≤ t ∧ (K *ᵥ v) x = 1 ∧
      ∀ i, f i y ≠ f x y → (K *ᵥ v) i = 0) :
    Tests f z P t := by
  apply from_local (R := R) ht hr
  intro x y h
  obtain ⟨v,hv,hx,hy⟩ := hp x y h
  let a := zᵀ *ᵥ v
  let b := Rᵀ *ᵥ v
  have h₁ : a ⬝ᵥ a + b ⬝ᵥ b ≤ t := by
    unfold a b
    rw [form,form,← dotProduct_add,← add_mulVec,he]
    exact hv
  have h₂ (i) : a ⬝ᵥ z i + b ⬝ᵥ R i = (K *ᵥ v) i := by
    rw [dotProduct_comm a,dotProduct_comm b,← he,add_mulVec,Pi.add_apply,
      ← mulVec_mulVec,← mulVec_mulVec]
    rfl
  have hb : b ⬝ᵥ b ≤ t := (le_add_of_nonneg_left (nn a)).trans h₁
  refine ⟨a,-b,(le_add_of_nonneg_right (nn b)).trans h₁,by simpa using hb,?_,?_⟩
  · have hu : b ⬝ᵥ R x ≤ 1/4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      exact ((cs b (R x)).trans (mul_le_mul_of_nonneg_right hb (nn _))).trans
        ((hr x).trans (by norm_num))
    linarith only [h₂ x,hx,hu]
  intro i hi
  rw [neg_dotProduct]
  exact eq_neg_of_add_eq_zero_left ((h₂ i).trans (hy i hi))

end LogRank.StatePick

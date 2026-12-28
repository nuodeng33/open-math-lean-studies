module

public import LogRank.MatrixShrink

/-! Two variational estimates. One controls a fixed witness, and
the other compares with an arbitrary earlier compression. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


theorem Shrink.basic (h : Shrink M t P) (v w : I → ℝ) :
    (Mᵀ *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ (v - P *ᵥ v)) = t * (w ⬝ᵥ (P *ᵥ v)) := by
  rw [← adjoint,h.normal,dotProduct_smul,smul_eq_mul]

theorem Shrink.positive (h : Shrink M t P) (v : I → ℝ) :
    0 ≤ (v - P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  apply nonneg_of_mul_nonneg_right _ h.pos
  rw [← h.basic]
  exact nn _

theorem Shrink.short (h : Shrink M t P) : Angle.short P := by
  intro v
  have h₁ := h.positive v
  rw [sub_dotProduct] at h₁
  have h₂ := en_nn (v - P *ᵥ v)
  rw [en_sub] at h₂
  unfold en at h₂
  linarith only [h₁,h₂]

theorem Shrink.drop (h : Shrink M t P) (v : I → ℝ) :
    en (v - P *ᵥ v) ≤ en v := by
  rw [en_sub]
  have h₁ := h.positive v
  rw [sub_dotProduct] at h₁
  unfold en
  linarith only [h₁,nn (P *ᵥ v)]

theorem Shrink.minimal (h : Shrink M t P) (v w : I → ℝ) :
    en (Mᵀ *ᵥ (v - P *ᵥ v)) + t * en (P *ᵥ v)
      ≤ en (Mᵀ *ᵥ (v-w)) + t * en w := by
  have hv := h.basic v (w - P *ᵥ v)
  let e := w - P *ᵥ v
  let a := Mᵀ *ᵥ (v - P *ᵥ v)
  let b := Mᵀ *ᵥ e
  have hh : b ⬝ᵥ a = t * (e ⬝ᵥ P *ᵥ v) := hv
  change en a + _ ≤ _ + _
  rw [show v-w = v - P *ᵥ v - e by unfold e; abel,Matrix.mulVec_sub]
  change _ ≤ en (a-b) + _
  have hw : en w = en e + en (P *ᵥ v) + 2*(e ⬝ᵥ P *ᵥ v) := by
    conv_lhs => rw [show w = e + P *ᵥ v by unfold e; abel]
    simp only [en,add_dotProduct,dotProduct_add,dotProduct_comm (P *ᵥ v) e]
    ring
  rw [hw,en_sub,dotProduct_comm a b,hh]
  linarith only [en_nn b,mul_nonneg h.pos.le (en_nn e)]

theorem Shrink.output (h : Shrink M t P) (v : I → ℝ) :
    t * en (P *ᵥ v) ≤ en (Mᵀ *ᵥ v) := by
  have ht := h.minimal v 0
  rw [sub_zero,show en (0 : I → ℝ) = 0 from zero_dotProduct _,mul_zero,add_zero] at ht
  exact (le_add_of_nonneg_left (en_nn _)).trans ht

theorem Shrink.approx (h : Shrink M t P) (v : I → ℝ) (w : J → ℝ) :
    en (v-P *ᵥ v) ≤ en (v-M *ᵥ w) + t * en w := by
  let e := v - P *ᵥ v
  let y := Mᵀ *ᵥ e
  have hy : en y = t * (e ⬝ᵥ P *ᵥ v) := h.basic v e
  have hl : en (t • w) = t^2 * en w := by
    rw [en,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq];rfl
  have h₁ := en_nn (y - t • w)
  rw [en_sub,hl,dotProduct_smul,smul_eq_mul,hy] at h₁
  have h₂ := en_nn (e - (v - M *ᵥ w))
  rw [en_sub,dotProduct_sub,adjoint] at h₂
  have he : en e = e ⬝ᵥ v - e ⬝ᵥ P *ᵥ v := dotProduct_sub ..
  have hh : 0 ≤ e ⬝ᵥ P *ᵥ v := h.positive _
  apply le_of_mul_le_mul_left _ h.pos
  change t*en e ≤ _
  change 0 ≤ en e + en (v - M *ᵥ w) - 2 * (e ⬝ᵥ v - y ⬝ᵥ w) at h₂
  linarith only [h₁,mul_nonneg h.pos.le h₂,mul_nonneg h.pos.le hh,congrArg (t * ·) he]

end LogRank.Compression

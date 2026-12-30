module

public import LogRank.ForkCross

/-! The ordinary real rank of the vector-valued translation matrix
bounds the number of nonzero Fourier coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Matrix
open scoped Classical

variable {G L : Type} [Fintype G] [Fintype L] [AddCommGroup G]

def translates (f : G → L → ℝ) : Matrix G (G × L) ℝ :=
  Matrix.of fun x z => f (x+z.1) z.2

private def modes (W : Frame G) (f : G → L → ℝ) : Matrix G (G × L) ℝ :=
  Matrix.of fun z v => W.char z v.1 * fourier W f z v.2

private theorem modes_rank (W : Frame G) (f : G → L → ℝ) :
    (modes W f).rank ≤ (translates f).rank := by
  let U : Matrix G G ℝ := Matrix.of fun z x => (Fintype.card G:ℝ)⁻¹ * W.char z x
  let v (b : G × L) := (-b.1,b.2)
  have he : modes W f = U * (translates f).submatrix id v := by
    ext z b
    rcases b with ⟨g,l⟩
    simp only [modes,Matrix.mul_apply,submatrix_apply,id_eq,U,v,translates,of_apply]
    rw [← Equiv.sum_comp (Equiv.addRight g)
      (fun x => (Fintype.card G:ℝ)⁻¹ * W.char z x * f (x + -g) l)]
    simp only [Equiv.coe_addRight,add_neg_cancel_right,fourier,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    have hm : W.char z (x+g) = W.char z x * W.char z g := by
      rw [W.symm z (x+g),W.mult,W.symm x z,W.symm g z]
    rw [hm]
    ring
  rw [he]
  exact (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)

private theorem modes_gram (W : Frame G) (f : G → L → ℝ) :
    modes W f * (modes W f)ᵀ =
      Matrix.diagonal (fun z => (Fintype.card G:ℝ) * (fourier W f z ⬝ᵥ fourier W f z)) := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.diagonal_apply]
  have h (g : G) : (∑ l, modes W f x (g,l) * (modes W f)ᵀ (g,l) y) =
      W.char x g * W.char y g * (fourier W f x ⬝ᵥ fourier W f y) := by
    rw [dotProduct,Finset.mul_sum]
    exact sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _
  simp only [h,← Finset.sum_mul,W.gram]
  split <;> simp_all only [zero_mul]

theorem translate_rank (W : Frame G) (f : G → L → ℝ) :
    (univ.filter fun z => fourier W f z ≠ 0).card ≤ (translates f).rank := by
  have hr := (rank_mul_le_left (modes W f) (modes W f)ᵀ).trans (modes_rank W f)
  rw [modes_gram,rank_diagonal] at hr
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  apply le_trans _ hr
  rw [← Fintype.card_coe]
  apply le_of_eq
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun z => by simp [hc,dotProduct_self_eq_zero]

theorem translate_rank_map {H : Type} [Fintype H] [AddCommGroup H]
    (A : H → G) (hA : ∀ x y, A (x+y) = A x + A y) (f : G → L → ℝ) :
    (translates (fun x => f (A x))).rank ≤ (translates f).rank := by
  have he : translates (fun x => f (A x)) =
      (translates f).submatrix A (fun z : H × L => (A z.1,z.2)) := by
    ext x z
    simp only [translates,of_apply,submatrix_apply,hA]
  rw [he]
  exact rank_submatrix_le _ _ _

theorem translate_rank_linear {n : ℕ} (A : Cube n →ₗ[ZMod 2] Cube n)
    (f : Cube n → L → ℝ) :
    (translates (fun x => f (A x))).rank ≤ (translates f).rank :=
  translate_rank_map A (map_add A) f

end LogRank.Fork

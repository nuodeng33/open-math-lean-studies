module

public import RA18.SparseIndexAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The residual at an omitted basis label. At a multiple exchange,
the residual sign rule holds pointwise and its top exterior moment
vanishes. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index.Prices
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {Q : Chart ι r}
    {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ} (P : Prices Q u)

def residual (i : Fin r) (S : Q.tests) :=
  if (Q.lead i).val ∈ S.val then 0 else P.X i S

theorem residual_eq (i : Fin r) :
    P.residual i = (1-Q.d i) • P.X i + Q.d i • (Q.T * P.B) i := by
  rw [P.X_eq,P.TB_eq]
  funext S
  unfold residual
  rw [P.X_eq]
  let c := Real.sqrt (Q.d i)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (Q.d_pos i)).ne'
  have hs : c^2 = Q.d i := Real.sq_sqrt (Q.d_pos i).le
  let a := if (Q.lead i).val ∈ S.val then (1:ℝ) else 0
  have hf : Joint.select S.val Q.w (Q.lead i) = a-Q.d i := by
    simp [Joint.select,a,Chart.d]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dev,hf]
  change (if (Q.lead i).val ∈ S.val then 0 else c * _) =
    (1-Q.d i)*(c*_) + Q.d i * (-c⁻¹ * _)
  rw [← hs]
  unfold a
  split <;> field_simp <;> ring

theorem residual_nonpos {i k : Fin r} (hne : i ≠ k) :
    P.residual i ⬝ᵥ P.residual k ≤ 0 := by
  apply sum_nonpos
  intro S _
  unfold residual
  by_cases hi : (Q.lead i).val ∈ S.val
  · rw [ite_eq_left hi,zero_mul]
  by_cases hk : (Q.lead k).val ∈ S.val
  · rw [ite_eq_left hk,mul_zero]
  rw [ite_eq_right hi,ite_eq_right hk]
  change Real.sqrt (P.p S) * P.z S i * (Real.sqrt (P.p S) * P.z S k) ≤ 0
  rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (P.cert.nonneg S)]
  exact mul_nonpos_of_nonneg_of_nonpos (P.cert.nonneg S) ((P.h S).opposed i k hne hi hk)

theorem negative (h : Normal Q g u v) (i k : Fin r) (hne : i ≠ k) :
    P.X i ⬝ᵥ P.X k < 0 := by
  have he := P.residual_nonpos hne
  rw [P.residual_eq,P.residual_eq,add_dotProduct,dotProduct_add,dotProduct_add,
    smul_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    P.X_orthogonal_TB,dotProduct_comm ((Q.T * P.B) i) (P.X k),
    P.X_orthogonal_TB] at he
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero] at he
  have hp := mul_pos (Q.d_pos i) (mul_pos (Q.d_pos k) ((P.interior h).2.2 i k hne))
  by_contra! hn
  have hs := mul_nonneg (sub_pos.mpr (Q.d_lt i)).le
    (mul_nonneg (sub_pos.mpr (Q.d_lt k)).le hn)
  linarith only [he,hp,hs]

theorem residual_pos (h : Normal Q g u v) (i : Fin r) :
    0 < P.residual i ⬝ᵥ (P.Bᵀ *ᵥ v) := by
  rw [P.residual_eq,add_dotProduct,smul_dotProduct,smul_dotProduct,
    P.X_orthogonal_top,smul_zero,zero_add,smul_eq_mul]
  exact mul_pos (Q.d_pos i) ((P.interior h).2.1 i)

theorem top_vanish (h : Normal Q g u v) (S : Q.tests) (i k : Fin r)
    (hne : i ≠ k) (hi : (Q.lead i).val ∉ S.val)
    (hk : (Q.lead k).val ∉ S.val) : (P.Bᵀ *ᵥ v) S = 0 := by
  obtain ⟨hu,hz⟩ := (P.h S).invisible i k hne hi hk
  have he : P.Bᵀ S = Real.sqrt (P.p S) • (Q.Tᵀ *ᵥ P.z S) := by
    rw [← Q.tail_external S hz]
    rfl
  change P.Bᵀ S ⬝ᵥ v = 0
  rw [he,smul_dotProduct,← vecMul_transpose,← dotProduct_mulVec,transpose_transpose,
    h.forward,dotProduct_smul,dotProduct_comm (P.z S) u,hu,smul_zero,smul_zero]

end RA18.Weight.Index.Prices

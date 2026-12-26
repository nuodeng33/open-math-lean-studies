module

public import TR03.ReverseDelete
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the deletion bound to the complementary projection and
switch the resulting quadratic bound back to the selected rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Reverse
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : Sq ι} {u : ℝ} {n r : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem start_inv (hp : Projection P) (hu : 0 < u) :
    ((1-P)+u • (1 : Sq ι))⁻¹ = (1+u)⁻¹ • (1+u⁻¹ • P) := by
  apply inv_eq_left_inv
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_one,hp.idem,sub_self,zero_add,Matrix.mul_smul,
    Matrix.mul_one,smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
  rw [show (1-P)+u • (1 : Sq ι)+P = (1+u) • (1 : Sq ι) by rw [add_smul,one_smul]; abel]
  rw [smul_smul,inv_mul_cancel₀ (by positivity : (1:ℝ)+u ≠ 0),one_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem start_cost (hp : Projection P) (hu : 0 < u) :
    (((1-P)+u • (1 : Sq ι))⁻¹).trace ≤ (Fintype.card ι : ℝ)+u⁻¹*P.trace := by
  rw [start_inv hp hu,trace_smul,trace_add,trace_one,trace_smul,smul_eq_mul,smul_eq_mul]
  have he : 0 ≤ P.trace := hp.psd.trace_nonneg
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))

omit [Fintype κ] [DecidableEq κ] in
theorem initial (hP : Projection P) {r : ℕ} (hr : 0 < r)
    (hn : 2*r < Fintype.card ι) (hh : 2*P.trace ≤ 3*(r:ℝ)) :
    let u := (r:ℝ)/(4 * Fintype.card ι)
    (((1-P)+u • (1 : Sq ι))⁻¹).trace ≤ 7*(Fintype.card ι:ℝ) := by
  have h₁ : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have h₂ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  refine (start_cost hP (by positivity : 0 < (r:ℝ)/(4*Fintype.card ι))).trans ?_
  rw [inv_div]
  field_simp
  linarith only [hh]

omit [Fintype κ] [DecidableEq κ] in
theorem remaining_cap (hp : Projection P) (hr : 0 < r) (hn : 2*r < Fintype.card ι)
    (hh : 2*P.trace ≤ 3*(r:ℝ)) :
    ∃ f : Fin (Fintype.card ι - 2*r) ↪ ι,
      (((1:ℝ)-r/(28*Fintype.card ι)) • (1 : Sq (Fin (Fintype.card ι - 2*r)))
        - P.submatrix f f).PosSemidef := by
  have h₁ : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  let u := (r:ℝ)/(4*Fintype.card ι)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hd : ((1-P)+u • (1 : Sq ι)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hu).add_posSemidef hp.compl.psd
  obtain ⟨f,hf⟩ := delete_many (2*r) (a := Fintype.card ι - 2*r)
    (by omega) (by omega) hd (by positivity : 0 < 7*(Fintype.card ι:ℝ)) (initial hp hr hn hh)
  refine ⟨f,?_⟩
  have he : ((1-P)+u • (1 : Sq ι)).submatrix f f =
      (1 : Sq ι).submatrix f f - P.submatrix f f + u • ((1 : Sq ι).submatrix f f) := rfl
  rw [he,Matrix.submatrix_one _ f.injective] at hf
  have hc : (1:ℝ)-r/(28*Fintype.card ι) = 1+u-((2*r:ℕ):ℝ)*(7*(Fintype.card ι:ℝ))⁻¹ := by
    unfold u
    push_cast
    field_simp
    ring
  rw [hc,sub_smul,add_smul,one_smul]
  convert hf.posSemidef using 1
  abel

theorem flip {A : Matrix ι κ ℝ} (hu : 0 < u)
    (h : (u • (1 : Sq ι) - A*Aᵀ).PosSemidef) :
    (u • (1 : Sq κ) - Aᵀ*A).PosSemidef := by
  let B := u • (1 : Sq κ) - Aᵀ*A
  have hs : Bᵀ = B := by
    simp only [B,transpose_sub,transpose_mul,transpose_transpose,transpose_smul,transpose_one]
  have hh := compress_psd h Aᵀ
  rw [transpose_transpose] at hh
  have hB := posSemidef_conjTranspose_mul_self B
  rw [conjTranspose_eq_transpose_of_trivial,hs] at hB
  have he : Aᵀ * (u • (1 : Sq ι) - A*Aᵀ) * A + B*B = u • B := by
    have h₀ : Aᵀ * (u • (1 : Sq ι) - A*Aᵀ) * A = B*(Aᵀ*A) := by
      rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ]
      unfold B
      simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]
    rw [h₀,← Matrix.mul_add,show Aᵀ*A + B = u • (1 : Sq κ) by unfold B; abel,
      Matrix.mul_smul,Matrix.mul_one]
  have ht := (hh.add hB).smul (inv_nonneg.mpr hu.le)
  rw [he,smul_smul,inv_mul_cancel₀ hu.ne',one_smul] at ht
  exact ht

end TR03.Reverse

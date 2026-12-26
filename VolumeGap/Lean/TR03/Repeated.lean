module

public import TR03.Deletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Repeated observations of one mean give a low-energy contrast.
This also handles unused coordinates with no mean component. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Sq ι} {a : ℝ}

theorem inverse_test (hh : H.PosDef) (i : ι) (x : ι → ℝ) :
    2*x i - x ⬝ᵥ (H *ᵥ x) ≤ H⁻¹ i i := by
  let y := H⁻¹ *ᵥ (Pi.single i 1)
  have hy : H *ᵥ y = Pi.single i 1 := by
    unfold y
    rw [mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'),one_mulVec]
  have hv : y ᵥ* H = Pi.single i 1 := by rw [← mulVec_transpose,transpose_pd hh,hy]
  have hu := hh.posSemidef.dotProduct_mulVec_nonneg (y-x)
  rw [star_trivial,mulVec_sub,hy,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_mulVec y,hv,single_dotProduct,dotProduct_single,dotProduct_single] at hu
  have he : y i = H⁻¹ i i := by unfold y; rw [mulVec_single_one]; rfl
  linarith only [hu,he]

theorem small_energy (hh : H.PosDef) (ha : 0 < a) {i : ι} {x : ι → ℝ} (hx : x i = 1)
    (he : x ⬝ᵥ (H *ᵥ x) ≤ 4*a) : 1 / (4*a) ≤ H⁻¹ i i := by
  have hu := inverse_test hh i ((4*a)⁻¹ • x)
  rw [Pi.smul_apply,smul_eq_mul,hx,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul] at hu
  have hp : 0 < 4*a := by positivity
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg ((4*a)⁻¹))
  rw [pow_two,mul_assoc,mul_assoc _ _ (4*a),inv_mul_cancel₀ hp.ne',mul_one] at he'
  rw [one_div]
  linarith only [hu,he']

theorem lonely (hh : H.PosDef) (ha : 0 < a) (i : ι) (hi : H i i ≤ a) :
    1 / (4*a) ≤ H⁻¹ i i := by
  apply small_energy hh ha (x := Pi.single i 1) (Pi.single_eq_same ..)
  rw [mulVec_single_one,single_dotProduct,Matrix.col_apply]
  linarith

theorem duplicate (hh : H.PosDef) (ha : 0 < a) (i j : ι) (hne : i ≠ j)
    (he : H i i + H j j - H i j - H j i ≤ 4*a) :
    1 / (4*a) ≤ H⁻¹ i i := by
  refine small_energy hh ha (x := Pi.single i 1 - Pi.single j 1)
    (by simp [hne]) ?_
  rw [mulVec_sub,mulVec_single_one,mulVec_single_one,sub_dotProduct,
    single_dotProduct,single_dotProduct,Pi.sub_apply,Pi.sub_apply]
  simp only [Matrix.col_apply]
  linarith only [he]

theorem contrast_lower (h : H.PosSemidef) (i j : ι) :
    0 ≤ H i i + H j j + H i j + H j i := by
  have hu := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  rw [star_trivial,mulVec_add,mulVec_single_one,mulVec_single_one,add_dotProduct,
    single_dotProduct,single_dotProduct,Pi.add_apply,Pi.add_apply] at hu
  simp only [Matrix.col_apply] at hu
  linarith only [hu]

theorem many_costs (hh : H.PosDef) (ha : 0 < a) (S : Finset ι)
    (hS : ∀ i ∉ S, H i i ≤ a ∨ ∃ j, i ≠ j ∧ H i i + H j j - H i j - H j i ≤ 4*a) :
    ((Fintype.card ι : ℝ) - S.card) / a ≤ 4 * (H⁻¹).trace := by
  have hb (i : ι) (hi : i ∈ Sᶜ) : 1/(4*a) ≤ H⁻¹ i i := by
    rcases hS i (mem_compl.mp hi) with h|⟨j,hj,he⟩
    · exact lonely hh ha i h
    exact duplicate hh ha i j hj he
  have he := (sum_le_sum hb).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hh.inv.diag_pos.le))
  rw [sum_const,card_compl,nsmul_eq_mul,Nat.cast_sub (card_le_univ _)] at he
  change _ ≤ 4 * ∑ i, H⁻¹ i i
  field_simp at he ⊢
  linarith only [he]

end TR03

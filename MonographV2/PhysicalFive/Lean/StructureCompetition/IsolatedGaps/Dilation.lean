module

public import StructureCompetition.IsolatedGaps.Pullback

/-! A continuous real cubic inverse and exact normalized rows under signed input dilation. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

lemma cube_surjective : Function.Surjective (fun x : ℝ => x^3) := by
  intro x
  rcases le_total 0 x with h|h
  · exact ⟨_,Real.rpow_inv_natCast_pow h (by decide : 3 ≠ 0)⟩
  have he := Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : 3 ≠ 0)
  exact ⟨-((-x)^((↑(3:ℕ):ℝ)⁻¹)),by dsimp only;rw [Odd.neg_pow (by decide : Odd 3),he,neg_neg]⟩

def cube : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (Odd.strictMono_pow (by decide : Odd 3)) cube_surjective

def root3 (x : ℝ) := cube.symm x

lemma root3_continuous : Continuous root3 := cube.symm.continuous
lemma root3_cube (x : ℝ) : root3 (x^3) = x := cube.symm_apply_apply _
lemma cube_root3 (x : ℝ) : root3 x ^ 3 = x := cube.apply_symm_apply _

lemma root3_ne {x : ℝ} (hx : x ≠ 0) : root3 x ≠ 0 := by
  intro h
  have := cube_root3 x
  rw [h,zero_pow (by decide : 3 ≠ 0)] at this
  exact hx this.symm

def dilate (n : ℕ) (a : ℝ) (Y : ℝ[X]) :=
  C ((a^n)⁻¹) * Y.comp (C a * X)

lemma dilate_row (n : ℕ) {a : ℝ} (ha : a ≠ 0) (Y : ℝ[X]) {j : ℕ} (hj : j ≤ n) :
    (dilate n a Y).coeff (n-j) = Y.coeff (n-j)/a^j := by
  rw [dilate,coeff_C_mul,scale_coeff]
  have h : a^n = a^(n-j)*a^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [h]
  field_simp

lemma dilate_degree (n : ℕ) {a : ℝ} (ha : a ≠ 0) (Y : ℝ[X]) :
    (dilate n a Y).natDegree = Y.natDegree := by
  rw [dilate,natDegree_C_mul (inv_ne_zero (pow_ne_zero n ha)),
    natDegree_comp,natDegree_C_mul ha,natDegree_X,mul_one]

lemma dilate_one (n : ℕ) (Y : ℝ[X]) : dilate n 1 Y = Y := by simp [dilate]

lemma block_of_rows {l : Level} {Y : ℝ[X]} (hd : Y.natDegree = l.degree)
    (ht : Y.coeff l.degree = 1) (hc : Y.coeff (l.degree-1) = 0) : MonicBlock l.height Y := by
  refine ⟨aligned_iff.mpr ⟨hd.le,?_⟩,ht⟩
  rw [mul_zero,zero_mul]
  exact hc

theorem dilate_block {l : Level} {Y : ℝ[X]} (h : MonicBlock l.height Y)
    {a : ℝ} (ha : a ≠ 0) : MonicBlock l.height (dilate l.degree a Y) := by
  apply block_of_rows (l := l)
  · rw [dilate_degree _ ha,h.degree];rfl
  · rw [dilate,coeff_C_mul,scale_coeff,show Y.coeff l.degree = 1 from h.2,mul_one,
      inv_mul_cancel₀ (pow_ne_zero _ ha)]
  have := l.degree_pos
  rw [dilate_row _ ha _ (by omega),show Y.coeff (l.degree-1) = 0 from h.next,zero_div]

end

end StructureCompetition.IsolatedGaps

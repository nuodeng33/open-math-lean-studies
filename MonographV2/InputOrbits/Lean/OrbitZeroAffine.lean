import OrbitZeroModel
import StructureCompetition.PrefixFamilies.Moved
import StructureCompetition.PrefixFamilies.Thin
import Mathlib.Analysis.Real.Sqrt

/-! Evaluate the inverse affine change on the original coefficient
vector. Both its leading coefficient and its exact degree are retained. -/

namespace MF25.OrbitZero
open Polynomial StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section

variable {r : ℕ} {θ : ℝ[X] → Prop} {a : ℝ}
def move (p : ℝ[X]) (a b : ℝ) : ℝ[X] := p.comp (C a * X + C b)

lemma degree_move (p : ℝ[X]) (ha : a ≠ 0) (b : ℝ) : (move p a b).natDegree = p.natDegree := by
  have hd : (C a*X+C b).natDegree = 1 := by
    rw [natDegree_add_C,natDegree_C_mul ha,natDegree_X]
  rw [move,natDegree_comp,hd,mul_one]

lemma undo (p : ℝ[X]) (ha : a ≠ 0) (b : ℝ) :
    move (move p a b) a⁻¹ (-b/a) = p := by
  have h : (C a*X + C b).comp (C a⁻¹*X + C (-b/a)) = X := by
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp,mul_add,←mul_assoc,←map_mul,
      mul_inv_cancel₀ ha,map_one,one_mul,←map_mul,mul_div_cancel₀ _ ha,map_neg]
    ring
  rw [move,move,comp_assoc,h,comp_X]

lemma image_domain : image θ r ⊆ domain r := by
  rintro _ ⟨p,_,d,nz,a,b,ha,rfl⟩
  have e := (degree_move p ha b).trans d
  change (move p a b).coeff r ≠ 0
  have ne : move p a b ≠ 0 := by
    intro h
    apply nz
    rw [←undo p ha b,h,move,zero_comp]
  rw [←e]
  exact leadingCoeff_ne_zero.mpr ne

lemma possible {x : VectorAt r} (hx : x ∈ domain r) :
    x ∈ image θ r ↔ ∃ a b : ℝ, a ≠ 0 ∧ θ (move (polynomial x) a b) := by
  constructor
  · rintro ⟨p,hp,dp,_,a,b,ha,eq⟩
    have e : polynomial x = move p a b := by
      ext i
      by_cases h : i < r+1
      · let j : Fin (r+1) := ⟨i,h⟩
        exact (polynomial_coeff x j).trans (congrFun eq j).symm
      have d := (polynomial_degree hx).1
      have k := (degree_move p ha b).trans dp
      rw [coeff_eq_zero_of_natDegree_lt (show (polynomial x).natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show (move p a b).natDegree < i by omega)]
    exact ⟨_,_,inv_ne_zero ha,by rwa [e,undo p ha b]⟩
  rintro ⟨a,b,ha,hp⟩
  obtain ⟨d,nz⟩ := polynomial_degree hx
  have n : move (polynomial x) a b ≠ 0 := by
    intro h
    apply nz
    rw [←undo (polynomial x) ha b,h,move,zero_comp]
  refine ⟨_,hp,(degree_move _ ha b).trans d,n,a⁻¹,-b/a,inv_ne_zero ha,?_⟩
  change vector r (move (move (polynomial x) a b) a⁻¹ (-b/a)) = x
  rw [undo _ ha]
  exact funext (polynomial_coeff x)

lemma move_scale_coeff (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial i c =>
    rw [monomial_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul,coeff_X_pow,coeff_monomial]
    by_cases h : k=i
    · subst k; simp; ring
    simp [h]

lemma move_coeff (p : ℝ[X]) (h : p.natDegree ≤ r) (a b : ℝ) (k : ℕ) :
    (move p a b).coeff k =
      a^k * ∑ j ∈ Finset.range (r-k+1), ((j+k).choose k : ℝ)*p.coeff (j+k)*b^j := by
  have hd : (hasseDeriv k p).natDegree < r-k+1 := by
    have := natDegree_hasseDeriv_le p k
    omega
  rw [move,← show (X+C b).comp (C a*X) = C a*X+C b by simp [add_comp],
    ←comp_assoc,←taylor_apply,move_scale_coeff]
  simp only [taylor_coeff,eval_eq_sum_range' hd,hasseDeriv_coeff]

lemma input_coeff {x : VectorAt r} (i : ℕ) (hi : i ≤ r) :
    (polynomial x).coeff i = x ⟨i,by omega⟩ :=
  polynomial_coeff x ⟨i,by omega⟩

#print axioms image_domain
#print axioms possible
#print axioms move_coeff

end
end MF25.OrbitZero

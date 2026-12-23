module

public import StructureCompetition.Physical45.Extraction

/-! NIL-PHYSICAL-44. An exact difference quotient for translation, continuous at zero without any puncture. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

def inc (p : ℝ[X]) (u : ℝ) : ℝ[X] :=
  make (fun i : Fin 45 => ((hasseDeriv i.val p).divX).eval u)

lemma eval_at_zero (p : ℝ[X]) : eval 0 p = p.coeff 0 := by
  rw [← coeff_zero_eq_eval_zero]

lemma divided (p : ℝ[X]) (u : ℝ) : eval u p = p.coeff 0 + u * eval u p.divX := by
  calc
    _ = eval u (p.divX * X + C (p.coeff 0)) := congrArg (eval u) p.divX_mul_X_add.symm
    _ = _ := by simp;ring

lemma translation (hp : p.natDegree < 45) (u : ℝ) :
    taylor u p = p + u • inc p u := by
  ext j
  rw [coeff_add,smul_eq_C_mul,coeff_C_mul]
  by_cases h : j < 45
  · rw [taylor_coeff,inc,make_get _ (⟨j,h⟩ : Fin 45),divided,hasseDeriv_coeff]
    simp
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor p u).trans_lt
    (show p.natDegree < j by omega)),coeff_eq_zero_of_natDegree_lt
    (show p.natDegree < j by omega),inc,make_high _ (by omega)]
  ring

lemma inc_zero (hp : p.natDegree < 45) : inc p 0 = derivative p := by
  ext j
  rw [coeff_derivative]
  by_cases h : j < 45
  · rw [inc,make_get _ (⟨j,h⟩ : Fin 45),eval_at_zero,coeff_divX,hasseDeriv_coeff,
      add_comm 1 j]
    change ((j+1).choose j : ℝ) * p.coeff (j+1) = _
    rw [← Nat.choose_symm (show j ≤ j+1 by omega),show j+1-j=1 by omega]
    simp
    ring
  rw [inc,make_high _ (by omega),coeff_eq_zero_of_natDegree_lt
    (show p.natDegree < j+1 by omega),zero_mul]

end
end StructureCompetition.Physical45

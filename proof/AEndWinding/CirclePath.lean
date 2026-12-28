module

public import AEndWinding.Seam
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
namespace MultiplicationBudget.AEndWinding
open Set unitInterval Filter Topology
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def pairComplex (A B : ℝ → ℝ) (r : ℝ) : ℂ := ⟨A r,B r⟩

lemma pairComplex_ne (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0)) (r : ℝ) :
    pairComplex A B r ≠ 0 := by
  intro h
  exact hne r (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

def unitDirection (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0)) (r : ℝ) : Circle :=
  ⟨pairComplex A B r/(‖pairComplex A B r‖:ℂ),mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (pairComplex_ne A B hne r)))⟩

lemma unitDirection_cont (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0))
    (hA : Continuous A) (hB : Continuous B) : Continuous (unitDirection A B hne) := by
  apply Continuous.subtype_mk
  have h : Continuous (pairComplex A B) := by
    rw [show pairComplex A B = fun r => (A r:ℂ)+(B r:ℂ)*Complex.I by
      funext r; apply Complex.ext <;> simp [pairComplex,Complex.mul_re,Complex.mul_im]]
    fun_prop
  exact h.div (Complex.continuous_ofReal.comp h.norm)
    (fun r => by exact_mod_cast norm_ne_zero_iff.mpr (pairComplex_ne A B hne r))

lemma unitDirection_re (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0)) (r : ℝ) :
    (unitDirection A B hne r : ℂ).re = A r/‖pairComplex A B r‖ := Complex.div_ofReal_re _ _

lemma unitDirection_im (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0)) (r : ℝ) :
    (unitDirection A B hne r : ℂ).im = B r/‖pairComplex A B r‖ := Complex.div_ofReal_im _ _

def directionLoop (A B : ℝ → ℝ) (hne : ∀ r, (A r,B r) ≠ (0,0))
    (hA : Continuous A) (hB : Continuous B) (heA : A 1=A 0) (heB : B 1=B 0) :
    Path (AddCircle.homeomorphCircle'.symm (unitDirection A B hne 0))
      (AddCircle.homeomorphCircle'.symm (unitDirection A B hne 0)) where
  toFun t := AddCircle.homeomorphCircle'.symm (unitDirection A B hne t)
  continuous_toFun := AddCircle.homeomorphCircle'.symm.continuous.comp
    ((unitDirection_cont A B hne hA hB).comp continuous_subtypeVal)
  source' := rfl
  target' := by
    change AddCircle.homeomorphCircle'.symm (unitDirection A B hne 1) =
      AddCircle.homeomorphCircle'.symm (unitDirection A B hne 0)
    have he : pairComplex A B 1=pairComplex A B 0 := by
      apply Complex.ext <;> assumption
    apply congrArg AddCircle.homeomorphCircle'.symm
    apply Circle.ext
    change pairComplex A B 1 / (‖pairComplex A B 1‖:ℂ) =
      pairComplex A B 0 / (‖pairComplex A B 0‖:ℂ)
    rw [he]

end
end MultiplicationBudget.AEndWinding

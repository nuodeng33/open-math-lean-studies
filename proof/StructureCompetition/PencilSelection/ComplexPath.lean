module

public import StructureCompetition.PencilSelection.ComplexSamples

/-!
# A real polynomial path recognizing complex products

ONE-DIRECTION.md §3. Replace the imaginary unit by a real variable
in both operands. The extra term in their product is a multiple of
1+X². It vanishes again when the path is evaluated at the imaginary
unit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {u v r : FullTrace ℝ} {w : FullGauge ℝ} {a b : ℝ}

def productPath (u v r : FullTrace ℝ) (a b : ℝ) :=
  (((u.scalar C).combine (v.scalar C) 1 (C a+X*C b)).combine (r.scalar C) 1 (1+X^2))

theorem productPath_real (x : ℝ) :
    (productPath u v r a b).scalar (evalRingHom x) =
      (u.combine v 1 (a+x*b)).combine r 1 (1+x^2) := by
  rw [productPath,scalar_combine,scalar_combine,scalar_eval,scalar_eval,scalar_eval,
    map_one,map_add,map_add,map_mul,map_pow,realAt_C,realAt_C,realAt_X,map_one]

theorem productPath_imaginary :
    (productPath u v r a b).scalar (complexAt Complex.I) =
      (u.scalar Complex.ofRealHom).combine (v.scalar Complex.ofRealHom) 1
        ((a:ℂ)+Complex.I*b) := by
  rw [productPath,scalar_combine,scalar_combine,scalar_complex,scalar_complex,scalar_complex,
    map_one,map_add,map_add,map_mul,map_pow,complexAt_C,complexAt_C,complexAt_X,
    map_one,Complex.I_sq,add_neg_cancel]
  simp only [FullTrace.combine,one_mul,zero_mul,add_zero]

theorem path_tests_zero (h : ∀ x : ℝ,
    ((u.combine v 1 (a+x*b)).combine r 1 (1+x^2)).pass w) :
    (productPath u v r a b).pass (w.scalar C) := by
  let p := productPath u v r a b
  let g := w.scalar C
  have he (x : ℝ) : ((p.scalar (evalRingHom x)).pass (g.scalar (evalRingHom x))) := by
    rw [show p=productPath u v r a b from rfl,productPath_real,show g=w.scalar C from rfl,gauge_eval]
    exact h x
  constructor
  · apply Polynomial.funext
    intro x
    change (evalRingHom x) (obstruction g.toGauge p.toTrace) = eval x 0
    rw [scalar_primary,eval_zero]
    exact (he x).1
  apply Polynomial.funext
  intro x
  change (evalRingHom x) (cubicTest g p) = eval x 0
  rw [scalar_secondary,eval_zero]
  exact (he x).2

theorem path_complex_test (h : ∀ x : ℝ,
    ((u.combine v 1 (a+x*b)).combine r 1 (1+x^2)).pass w) :
    complexTest w u v ((a:ℂ)+Complex.I*b) := by
  obtain ⟨hp,hq⟩ := path_tests_zero h
  have hx := congrArg (complexAt Complex.I) hp
  have hy := congrArg (complexAt Complex.I) hq
  rw [scalar_primary,productPath_imaginary,gauge_complex,map_zero] at hx
  rw [scalar_secondary,productPath_imaginary,gauge_complex,map_zero] at hy
  exact ⟨hx,hy⟩

end
end StructureCompetition.PencilSelection

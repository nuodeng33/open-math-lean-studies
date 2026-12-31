import TriangleSharp

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

def elementary (a b c : E) : Tri E :=
  ((innerₗ E) a).smulRight (((innerₗ E) b).smulRight ((innerₗ E) c))

theorem elementaryValue (a b c x y z : E) :
    elementary a b c x y z = ⟪a,x⟫ * (⟪b,y⟫ * ⟪c,z⟫) := by
  simp only [elementary,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

def harmonic (a b : E) : Tri E :=
  elementary a a a + (-1:ℝ) • elementary a b b + (-1:ℝ) • elementary b a b +
    (-1:ℝ) • elementary b b a

theorem harmonicSymmetric (a b : E) : Symmetric (harmonic a b) := by
  constructor <;> intro x y z <;>
    simp only [harmonic,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,elementaryValue] <;> ring

theorem harmonicChart [DecidableEq I] (b : OrthonormalBasis (Option (Option I)) ℝ E) :
    coords (harmonic (b none) (b (some none))) b = triangle I := by
  funext i j k
  simp only [coords,harmonic,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,elementaryValue,OrthonormalBasis.inner_eq_ite]
  cases i with
  | none =>
    cases j <;> cases k <;> simp [triangle,column,diag]
    rename_i j k
    cases j <;> cases k <;> simp [adjoin]
  | some i =>
    cases j <;> cases k <;> simp [triangle,column,diag]
    all_goals
      rename_i j
      cases i <;> cases j <;> simp [adjoin]

theorem sharpExample [DecidableEq I] (b : OrthonormalBasis (Option (Option I)) ℝ E) :
    ∃ (t : Tri E) (x : E), Symmetric t ∧ ‖x‖=1 ∧ graph (coords t b)=0 ∧
      t x x x=1 ∧ energy (coords t b)=4 := by
  let t := harmonic (b none) (b (some none))
  have h : coords t b = triangle I := harmonicChart b
  refine ⟨t,b none,harmonicSymmetric ..,b.orthonormal.norm_eq_one _,?_,?_,?_⟩
  · rw [h,triangleZero]
  · change (coords t b) none none none = 1
    rw [h];rfl
  · rw [h,triangleNorm]

theorem sharpTwo :
    ∃ (t : Tri (EuclideanSpace ℝ (Option (Option Empty)))) (x : EuclideanSpace ℝ (Option (Option Empty))),
      Symmetric t ∧ ‖x‖=1 ∧ graph (coords t (EuclideanSpace.basisFun _ ℝ))=0 ∧
      t x x x=1 ∧ energy (coords t (EuclideanSpace.basisFun _ ℝ))=4 :=
  sharpExample (EuclideanSpace.basisFun _ ℝ)

end TriangleReturn

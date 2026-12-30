import KSFullRatForms

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

def realCurvature (P : M32) (Z : KSFull.Mat) (x : Base) (u v : P.TV x) : ℝ :=
  (extDeriv (connection P (overR Z)) (P.chart x x)
    ![P.trivial x u,P.trivial x v] / omega2).re

def wedgeHalf (P : M32) (Z : KSFull.Mat) (x : Base) (w : Fin 4 → P.TV x) : ℝ :=
  realCurvature P Z x (w 0) (w 1) * realCurvature P Z x (w 2) (w 3) -
  realCurvature P Z x (w 0) (w 2) * realCurvature P Z x (w 1) (w 3) +
  realCurvature P Z x (w 0) (w 3) * realCurvature P Z x (w 1) (w 2)

variable {P : M32} {Z : KSFull.Mat}

theorem fromAnyChart (h : atPoint P (overR Z)) (x : Base) (u v : P.TV x) (z : P.Space) :
    extDeriv (connection P (overR Z)) z ![P.trivial x u,P.trivial x v] / omega2 =
      Complex.ofReal (read₂ (overR Z) (P.realAt x u) (P.realAt x v)) := by
  rw [curvature h,mul_div_cancel_left₀ _ omegaNZ]
  rfl

theorem curvatureOnTorus (h : atPoint P (overR Z)) (x : Base) (u v : P.TV x) :
    realCurvature P Z x u v = read₂ (overR Z) (P.realAt x u) (P.realAt x v) := by
  rw [realCurvature,fromAnyChart h,Complex.ofReal_re]

theorem pullOnCover (h : atPoint P (overR Z)) (z : P.Space) (u v : C → ℝ) :
    realCurvature P Z (P.exp z) (P.vectorAt z u) (P.vectorAt z v) = read₂ (overR Z) u v := by
  rw [curvatureOnTorus h,P.recover,P.recover]

theorem wedgeValue (h : atPoint P (overR Z)) (x : Base) (w : Fin 4 → P.TV x) :
    wedgeHalf P Z x w = read₄ (sq4 (overR Z)) (P.realAt x (w 0))
      (P.realAt x (w 1)) (P.realAt x (w 2)) (P.realAt x (w 3)) := by
  simp only [wedgeHalf,read₄_square,curvatureOnTorus h]

theorem tensorToTangent {I : Type} [Fintype I] (F : I → KSFull.Mat) (q : I → ℚ)
    (p : ∀ i, atPoint P (overR (F i)))
    (m : (∑ i, (q i:ℝ) • sq4 (overR (F i))) = zL ℝ)
    (x : Base) (w : Fin 4 → P.TV x) :
    (∑ i, (q i:ℝ) * wedgeHalf P (F i) x w) = P.formAt x w := by
  change _ = read₄ (zL ℝ) (P.realAt x (w 0)) (P.realAt x (w 1))
     (P.realAt x (w 2)) (P.realAt x (w 3))
  have a : zL ℝ = fun i j k l => ∑ t, (q t:ℝ) * sq4 (overR (F t)) i j k l := by
    rw [←m]
    funext i j k l
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [a,read₄_sum (fun t => sq4 (overR (F t))) (fun i => (q i:ℝ))]
  exact Finset.sum_congr rfl fun i _ => congrArg ((q i:ℝ)*·) (wedgeValue (p i) _ _)

end
end KSGram

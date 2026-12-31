import TriangleMaximum

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

theorem scaleSymm {t : Tri E} (ht : Symmetric t) (a : ℝ) : Symmetric (a • t) := by
  constructor
  · intro x y z
    simp only [LinearMap.smul_apply, ht.front x y z]
  · intro x y z
    simp only [LinearMap.smul_apply, ht.back x y z]

theorem scaleEnergy (t : Tri E) (b : OrthonormalBasis I ℝ E) (a : ℝ) :
    energy (coords (a • t) b) = a^2 * energy (coords t b) := by
  simp only [coords,energy,CubicReturn.mass,LinearMap.smul_apply,smul_eq_mul,mul_pow,mul_sum]

theorem scaleGram (t : Tri E) (b : OrthonormalBasis I ℝ E) (a : ℝ) (i j : I) :
    gram (coords (a • t) b) i j = a^2 * gram (coords t b) i j := by
  simp only [coords,gram,LinearMap.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem scaleGraph (t : Tri E) (b : OrthonormalBasis I ℝ E) (a : ℝ) (i : I) :
    graph (coords (a • t) b) i = a^3 * graph (coords t b) i := by
  simp only [graph,scaleGram,mul_sum]
  simp only [coords,LinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem vanishScale (t : Tri E) (b : OrthonormalBasis I ℝ E)
    (h : graph (coords t b)=0) (a : ℝ) : graph (coords (a • t) b)=0 := by
  funext i
  rw [scaleGraph,h,Pi.zero_apply,mul_zero]

theorem energyNN (t : Tri E) (b : OrthonormalBasis I ℝ E) : 0 ≤ energy (coords t b) :=
  e_nn _

end TriangleReturn

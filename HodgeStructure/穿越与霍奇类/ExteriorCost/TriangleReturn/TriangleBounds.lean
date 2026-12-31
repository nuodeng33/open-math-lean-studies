import TriangleNorms

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] {c u : I → ℝ} {d : I → I → ℝ} {E : Cube I} {b U D W : ℝ}

theorem Names.vec (h : Names c u d E b U D W) : |innerVec u d| ≤ D*U^2 := by
  have hh := matrixDot d (fun i j => u i*u j)
  have hu : mass (fun i j => u i*u j)=(U^2)^2 := by
    rw [←h.vu, sq (vMass u), vMass, sum_mul_sum]
    simp only [mass,mul_pow]
  rw [hu,h.md,←mul_pow] at hh
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (mul_nonneg h.hd (sq_nonneg _)))

def flat (t : Cube I) (i : I) (k : I × I) : ℝ := t i k.1 k.2

theorem normFlat (t : Cube I) : mass (flat t) = energy t := by
  simp only [mass,flat,Fintype.sum_prod_type,energy]

theorem Names.mix (h : Names c u d E b U D W) : |mixed u d E| ≤ U*D*W := by
  have hh := matrixDot (fun i (p : I × I) => u i*d p.1 p.2) (flat E)
  have hu : mass (fun i (p : I × I) => u i*d p.1 p.2)=(U*D)^2 := by
    rw [mul_pow,←h.vu,←h.md,vMass,mass,mass,sum_mul_sum]
    simp only [Fintype.sum_prod_type,mul_pow,mul_sum]
  rw [hu,normFlat,h.ew,←mul_pow] at hh
  simp only [flat,Fintype.sum_prod_type,mul_assoc] at hh
  rw [mul_assoc]
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg
    (mul_nonneg h.hu (mul_nonneg h.hd h.hw)))

theorem Names.cube (h : Names c u d E b U D W) : |innerCube d| ≤ D^3 := by
  have hh := smallTri d d d (fun _ _ _ => 1) (fun _ _ _ => by simp)
  rw [h.md,show D^2*(D^2*D^2)=(D^3)^2 by ring] at hh
  simp only [tri,one_mul] at hh
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (pow_nonneg h.hd _))

theorem Names.total (h : Names c u d E b U D W) : |innerMass d E| ≤ D*W^2 := by
  have hh := smallTri d (flat E) (flat E) (fun _ _ _ => 1) (fun _ _ _ => by simp)
  rw [normFlat,h.ew,h.md,show D^2*(W^2*W^2)=(D*W^2)^2 by ring] at hh
  simp only [tri,flat,one_mul,Fintype.sum_prod_type,←mul_sum] at hh
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (mul_nonneg h.hd (sq_nonneg _)))

end TriangleReturn

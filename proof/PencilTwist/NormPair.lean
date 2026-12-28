module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Tactic.Ring

/-! Transfer represented binary norms through a finite field extension.
We take the determinant of the matrix with entries Xᵢⱼ + ωYᵢⱼ in
the quadratic algebra. No splitting or separability hypothesis is needed. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
open QuadraticAlgebra Matrix
noncomputable section
set_option maxHeartbeats 1600000

variable {K : Type*} [Field K]

theorem pencil_norm_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : K) (X Y : Matrix ι ι K) (hc : X * Y = Y * X) :
    ∃ u v : K, (X * X - a • (Y * Y)).det = u^2 - a*v^2 := by
  let Q := QuadraticAlgebra K a 0
  let z : Matrix ι ι Q := fun i j => ⟨X i j,Y i j⟩
  let φ := algebraMap K Q
  let σ := starRingEnd Q
  have hz : z * σ.mapMatrix z = φ.mapMatrix (X * X - a • (Y * Y)) := by
    apply Matrix.ext
    intro i j
    apply QuadraticAlgebra.ext
    · change reₗ a 0 (∑ k, (z i k)*(star (z k j))) = (X*X - a • (Y*Y)) i j
      rw [map_sum,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,
        ←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      change X i k * (X k j + 0*Y k j) + a*Y i k * (-Y k j) =
        X i k * X k j - a*(Y i k * Y k j)
      ring
    · change imₗ a 0 (∑ k, z i k * star (z k j)) = 0
      rw [map_sum]
      calc
        _ = (Y*X) i j - (X*Y) i j := by
          rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          change X i k * (-Y k j) + Y i k * (X k j + 0*Y k j) + 0*Y i k * (-Y k j) =
            Y i k * X k j - X i k * Y k j
          ring
        _ = 0 := by rw [hc,sub_self]
  refine ⟨z.det.re,z.det.im,?_⟩
  have h := congrArg Matrix.det hz
  rw [det_mul,←RingHom.map_det,←RingHom.map_det] at h
  have hh : algebraMap K Q z.det.norm = algebraMap K Q (X * X - a • (Y * Y)).det := by
    rw [algebraMap_norm_eq_mul_star]
    exact h
  have hs : z.det.norm = (X * X - a • (Y * Y)).det := congrArg QuadraticAlgebra.re hh
  rw [←hs,norm_def]
  ring

theorem norm_pair (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E]
    (a : K) (x y : E) : ∃ u v : K, Algebra.norm K (x^2 - a • (y^2)) = u^2 - a*v^2 := by
  classical
  let b := Module.finBasis K E
  let D := Algebra.leftMulMatrix b
  have hc : D x * D y = D y * D x := by rw [←map_mul,←map_mul,mul_comm x y]
  obtain ⟨u,v,h⟩ := pencil_norm_det a (D x) (D y) hc
  refine ⟨u,v,?_⟩
  rw [Algebra.norm_eq_matrix_det b,map_sub,map_smul,sq,sq,map_mul,map_mul]
  exact h

#print axioms pencil_norm_det
#print axioms norm_pair
end
end MultiplicationBudget.PencilTwist

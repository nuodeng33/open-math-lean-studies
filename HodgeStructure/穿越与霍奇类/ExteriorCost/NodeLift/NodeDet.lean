import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

open Matrix
namespace NodeLift

variable {R ι : Type*} [CommRing R]

theorem scale_prod (e : R) (a b : ι → R) (h : ∀ i, e * a i = e * b i)
    (s : Finset ι) : e * ∏ i ∈ s, a i = e * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, h,
        mul_assoc, mul_left_comm, ih, mul_left_comm]

variable [Fintype ι] [DecidableEq ι]

theorem scale_det (e : R) (X Y : Matrix ι ι R) (h : ∀ i j, e * X i j = e * Y i j) :
    e * X.det = e * Y.det := by
  rw [det_apply',det_apply',Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, scale_prod e (fun i => X (σ i) i)
    (fun i => Y (σ i) i) (fun i => h _ _), mul_left_comm]
end NodeLift

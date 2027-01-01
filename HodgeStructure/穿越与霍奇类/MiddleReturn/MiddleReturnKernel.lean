import MiddleReturnLift
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem unit_ker [FiniteDimensional K V] {L : Module.End K V}
    (h : ∀ v, L v = 0 → v = 0) : IsUnit L := by
  have hi : Function.Injective L := by
    intro v w hvw
    exact sub_eq_zero.mp (h (v - w) (by rw [map_sub,hvw,sub_self]))
  let e := LinearEquiv.ofBijective L ⟨hi,LinearMap.surjective_of_injective hi⟩
  refine invertible_of_sides (z := e.symm.toLinearMap) (w := e.symm.toLinearMap) ?_ ?_
  · ext v
    exact e.symm_apply_apply v
  · ext v
    exact e.apply_symm_apply v

theorem unit_on_projector [FiniteDimensional K V] (P L : Module.End K V)
    (hl : P * L = L) (hk : ∀ v, P v = v → P v + L v = 0 → v = 0) :
    IsUnit (1 + L) := by
  apply unit_ker
  intro v hv
  change v + L v = 0 at hv
  have hp : P v + P (L v) = 0 := by rw [← map_add,hv,map_zero]
  rw [← mul_apply_eq_comp,hl] at hp
  exact hk v (add_right_cancel (hp.trans hv.symm)) hp

end MiddleReturn

import JetCostPassage
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace JetCost

variable {k D B : Type*} [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup B] [Module k B]

/-- A nonzero functional on the minimal relation space cannot kill
the obstruction: a lift would preserve the values of all relations. -/
structure Presentation (k D B : Type*) [Field k] [AddCommGroup D] [Module k D]
    [AddCommGroup B] [Module k B] where
  tangent : ℕ
  parameter : ℕ
  total : ℕ
  image : ℕ
  error : D →ₗ[k] B
  feasible : D → Prop
  complete : ∀ x, error x = 0 → feasible x
  minimal : ∀ x, x ≠ 0 → ¬ feasible x
  height : parameter + tangent ≤ total + Module.finrank k D
  fibres : total ≤ image + tangent

variable (M : Presentation k D B)

theorem error_injective : Function.Injective M.error := by
  intro x y h
  apply sub_eq_zero.mp
  by_contra hn
  exact M.minimal _ hn (M.complete _ (by rw [map_sub,h,sub_self]))

variable [Module.Finite k B]

include M in
theorem relations_le : Module.finrank k D ≤ Module.finrank k B :=
  LinearMap.finrank_le_finrank_of_injective (error_injective M)

theorem image_cost : M.parameter ≤ M.image + Module.finrank k B := by
  have h := M.height
  have e := M.fibres
  have r := relations_le M
  omega

theorem one_parameter (lt : Module.finrank k B < M.parameter) : 0 < M.image := by
  have h := image_cost M
  omega

theorem rigid_cost (closed : M.image = 0) : M.parameter ≤ Module.finrank k B := by
  simpa only [closed,zero_add] using image_cost M

end JetCost

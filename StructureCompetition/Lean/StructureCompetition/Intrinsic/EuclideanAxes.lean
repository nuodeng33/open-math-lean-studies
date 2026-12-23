module

public import StructureCompetition.Intrinsic.MaximumAxes

/-! Dropping the smaller coordinate gives the sharp adaptive cost in the Euclidean plane. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Axes
open Metric
variable {X : Type} [NormedAddCommGroup X] [ProperSpace X] {A : J → Set X} {d : ℝ}

abbrev Plane := EuclideanSpace ℝ J
def euclideanAxes (i : J) : Set Plane := {x | x i = 0}
def radius : ℝ := 1 / Real.sqrt 2

lemma radius_pos : 0 < radius := by unfold radius;positivity
lemma radius_sq : radius ^ 2 = 1/2 := by
  rw [radius,div_pow,Real.sq_sqrt (by norm_num),one_pow]

lemma unit_iff (x : Plane) : x ∈ sphere (0 : Plane) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere,dist_zero_right,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]

lemma square (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

lemma hit_lower {i : J} {x : Plane} (hx : 0 ≤ x i) (y : Plane) (hy : y ∈ euclideanAxes i) :
    x i ≤ dist x y := by
  have h : y i = 0 := hy
  rw [← sq_le_sq₀ hx dist_nonneg,square]
  fin_cases i
  · change y 0 = 0 at h
    rw [h,sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  change y 1 = 0 at h
  rw [h,sub_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma fixed_unit (i : J) :
    ∃ x ∈ sphere (0:Plane) 1, ∀ y ∈ euclideanAxes i, 1 ≤ dist x y := by
  have ex : ∃ x ∈ sphere (0:Plane) 1, x i = 1 := by
    fin_cases i
    · exact ⟨!₂[1,0],(unit_iff _).mpr (by norm_num),rfl⟩
    exact ⟨!₂[0,1],(unit_iff _).mpr (by norm_num),rfl⟩
  obtain ⟨x,hx,eq⟩ := ex
  exact ⟨x,hx,fun y hy => eq.symm.trans_le
    (hit_lower (show 0 ≤ x i by rw [eq];exact zero_le_one) y hy)⟩

lemma upper (x : Plane) (hx : x ∈ sphere (0:Plane) 1) :
    ∃ i, ∃ y ∈ euclideanAxes i, dist x y ≤ radius := by
  have h := (unit_iff _).mp hx
  by_cases le : x 0^2 ≤ radius^2
  · refine ⟨0,!₂[0,x 1],rfl,?_⟩
    rw [← sq_le_sq₀ dist_nonneg radius_pos.le,square]
    change (x 0-0)^2 + (x 1-x 1)^2 ≤ _
    simpa using le
  refine ⟨1,!₂[x 0,0],rfl,?_⟩
  rw [← sq_le_sq₀ dist_nonneg radius_pos.le,square]
  change (x 0-x 0)^2 + (x 1-0)^2 ≤ _
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero]
  linarith [radius_sq]

lemma diagonal :
    ∃ x ∈ sphere (0:Plane) 1, ∀ i, ∀ y ∈ euclideanAxes i, radius ≤ dist x y := by
  let p : Plane := !₂[radius,radius]
  have coord (i : J) : p i = radius := by fin_cases i <;> rfl
  have hp : p ∈ sphere (0:Plane) 1 := by
    rw [unit_iff,coord,coord,radius_sq]
    norm_num
  exact ⟨p,hp,fun i y hy => (coord i).symm.trans_le
    (hit_lower (show 0 ≤ p i from radius_pos.le.trans_eq (coord i).symm) y hy)⟩

theorem euclidean :
    W euclideanAxes (sphere 0 1) 1 = 1 ∧ W_inf euclideanAxes (sphere 0 1) = 1/Real.sqrt 2 ∧
      Gamma euclideanAxes (sphere 0 1) = 1-1/Real.sqrt 2 :=
  costs (fun _ => rfl) fixed_unit upper diagonal

end Axes

end
end StructureCompetition.Intrinsic

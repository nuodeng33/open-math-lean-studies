module

public import StructureCompetition.PencilSelection.JetArithmetic

/-!
# Uniform first-order difference bounds

ONE-DIRECTION.md §1. A single row controls all pairs of points in
the closed box. The nonlinear part uses one factor of the box radius
and one factor of the distance between the two parameters.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure JetModels (p : SeedVector) (u : DyadicJet) (f : SeedVector → ℝ) : Prop where
  poly : RealProjection.IsPoly f
  center : f p = u.value
  mass : ∀ x ∈ jetBox p, |f x| ≤ u.mass
  slope : ∀ x ∈ jetBox p, ∀ y ∈ jetBox p, |f x-f y| ≤ u.slope*‖x-y‖
  curve : ∀ x ∈ jetBox p, ∀ y ∈ jetBox p,
    |f x-f y-u.evaluate (x-y)| ≤ u.curve*jetRadius*‖x-y‖

variable {p : SeedVector} {u v : DyadicJet} {f g : SeedVector → ℝ}

theorem JetModels.at_center (h : JetModels p u f) : |u.value| ≤ u.mass :=
  h.center ▸ h.mass p (box_center p)

theorem JetModels.to_center (h : JetModels p u f) {x : SeedVector} (hx : x ∈ jetBox p) :
    |f x-u.value| ≤ u.slope*jetRadius := by
  rw [← h.center]
  have he := Metric.mem_closedBall.mp hx
  rw [dist_eq_norm] at he
  exact (h.slope x hx p (box_center p)).trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem JetModels.add (h : JetModels p u f) (k : JetModels p v g) :
    JetModels p (jetAdd u v) (fun x => f x+g x) := by
  constructor
  · exact h.poly.add k.poly
  · rw [h.center,k.center,jetAdd_value]
  · intro x hx
    simp only [jetAdd,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (h.mass x hx) (k.mass x hx))
  · intro x hx y hy
    simp only [jetAdd,Nat.cast_add,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (h.slope _ hx _ hy) (k.slope _ hx _ hy))
  intro x hx y hy
  rw [jetAdd_evaluate,add_sub_add_comm,add_sub_add_comm]
  simp only [jetAdd,Nat.cast_add,add_mul]
  exact (abs_add_le ..).trans (add_le_add (h.curve _ hx _ hy) (k.curve _ hx _ hy))

theorem abs_product_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem JetModels.mul_bound (h : JetModels p u f) (k : JetModels p v g)
    {x y : SeedVector} (hx : x ∈ jetBox p) (hy : y ∈ jetBox p) :
    |f x*g x-f y*g y| ≤ (u.slope*v.mass+u.mass*v.slope:ℕ)*‖x-y‖ := by
  rw [show f x*g x-f y*g y = (f x-f y)*g y + f x*(g x-g y) by ring]
  refine (abs_add_le ..).trans ((add_le_add
    (abs_product_bound (h.slope _ hx _ hy) (k.mass _ hy))
    (abs_product_bound (h.mass _ hx) (k.slope _ hx _ hy))).trans_eq ?_)
  push_cast
  ring

theorem JetModels.times_center (h : JetModels p u f) (k : JetModels p v g)
    {x y z : SeedVector} (hx : x ∈ jetBox p) (hy : y ∈ jetBox p) (hz : z ∈ jetBox p) :
    |(f x-f y)*g z-u.evaluate (x-y)*v.value| ≤
      (u.curve*v.mass+u.slope*v.slope:ℕ)*jetRadius*‖x-y‖ := by
  rw [show (f x-f y)*g z-u.evaluate (x-y)*v.value =
      (f x-f y-u.evaluate (x-y))*v.value+(f x-f y)*(g z-v.value) by ring]
  refine (abs_add_le ..).trans ((add_le_add
    (abs_product_bound (h.curve _ hx _ hy) k.at_center)
    (abs_product_bound (h.slope _ hx _ hy) (k.to_center hz))).trans_eq ?_)
  push_cast
  ring

theorem JetModels.mul (h : JetModels p u f) (k : JetModels p v g) :
    JetModels p (jetMul u v) (fun x => f x*g x) := by
  constructor
  · exact h.poly.mul k.poly
  · rw [h.center,k.center,jetMul_value]
  · intro x hx
    simp only [jetMul,Nat.cast_mul]
    exact abs_product_bound (h.mass _ hx) (k.mass _ hx)
  · exact fun _ hx _ hy => h.mul_bound k hx hy
  intro x hx y hy
  rw [jetMul_evaluate,show f x*g x-f y*g y-(u.evaluate (x-y)*v.value+u.value*v.evaluate (x-y))
      = ((f x-f y)*g y-u.evaluate (x-y)*v.value) +
        ((g x-g y)*f x-v.evaluate (x-y)*u.value) by ring]
  refine (abs_add_le ..).trans ((add_le_add (h.times_center k hx hy hy)
    (k.times_center h hx hy hx)).trans_eq ?_)
  simp only [jetMul]
  push_cast
  ring

end
end StructureCompetition.PencilSelection

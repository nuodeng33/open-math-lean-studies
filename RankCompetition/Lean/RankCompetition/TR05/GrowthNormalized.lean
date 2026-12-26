module

public import RankCompetition.TR05.GrowthPoints
public import RankCompetition.TR05.GrowthCollision

/-!
Pass from nonzero homogeneous coordinates to the original affine
pivot chart, keeping the coefficients and velocities in the differential.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}


variable (p : Full n)
def point (x : Raw n S) (i : Coord p S) : ℝ := x i.1 i.2.val / x i.1 (p i.1)

def motion (x : Raw n S) (t : ℝ) (z : Coord p S → ℝ) : TangentData p S :=
  (prodCell x (origin p S))⁻¹ • (t,fun i => z i / point p x i)

variable {x : Raw n S}

theorem point_nonzero (hx : Nonvanishing x) (i : Coord p S) : point p x i ≠ 0 :=
  div_ne_zero (hx _ _) (hx _ _)

theorem prod_nonzero (hx : Nonvanishing x) (q : Cell n S) : prodCell x q ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => hx _ _

theorem motion_kernel (hx : Nonvanishing x) (t : ℝ) (z : Coord p S → ℝ)
    (h : motion p x t z = 0) : t = 0 ∧ z = 0 := by
  obtain hz := (smul_eq_zero.mp h).resolve_left (inv_ne_zero (prod_nonzero hx (origin p S)))
  refine ⟨congrArg Prod.fst hz,?_⟩
  funext i
  have hi : z i / point p x i = 0 := congrFun (congrArg Prod.snd hz) i
  exact (div_eq_zero_iff.mp hi).resolve_right (point_nonzero p hx i)

theorem val_div (hx : Nonvanishing x) (q : Cell n S) :
    (chart p S).val (point p x) q = prodCell x q / prodCell x (origin p S) := by
  rw [val_eq,prodCell,prodCell,← prod_div_distrib]
  refine prod_congr rfl ?_
  intro i _
  by_cases h : q i = p i
  · simp [h,origin,div_self (hx i (p i))]
  simp [h,origin,point]

theorem motion_apply (hx : Nonvanishing x) (t : ℝ) (z : Coord p S → ℝ) :
    reduced p x (motion p x t z) =
      t • (chart p S).val (point p x) + (chart p S).der (point p x) z := by
  ext q
  let C := chart p S
  have he : t * C.val (point p x) q + C.der (point p x) z q =
      C.val (point p x) q * (t + ∑ i ∈ C.mask q, z i / point p x i) :=
    Radix.log_line _ _ _ (point_nonzero p hx) _
  change _ = t * C.val (point p x) q + C.der (point p x) z q
  rw [he,motion,map_smul,Pi.smul_apply,smul_eq_mul,reduced_apply]
  dsimp only [C]
  rw [val_div p hx,div_eq_mul_inv]
  change _ = _ * (t + ∑ i ∈ mask p S q, z i / point p x i)
  ring

end Growth
end RankCompetition.TR05.Group

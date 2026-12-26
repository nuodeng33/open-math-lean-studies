module

public import RankCompetition.TR05.GrowthSolve

/-!
Homogeneous coordinates for a mixed pair. For a row q the angle
columns are linear functions of the selected entries. A single
logarithmic velocity multiplies the second group of angle columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

abbrev Input (n : Fin d → ℕ) (S : Finset (Fin d)) := Raw n S × Raw n S
abbrev Aux (n : Fin d → ℕ) (S : Finset (Fin d)) := (ℝ × Raw n S) × Raw n S
abbrev Core (p : Full n) (S : Finset (Fin d)) := TangentData p S × (Coord p S → ℝ)

def ell (v : Raw n S) (q : Cell n S) := ∑ i, v i (q i)

def wide (z : Input n S) : Aux n S →ₗ[ℝ] (Cell n S → ℝ) where
  toFun w q := law z.1 w.1 q + ell z.2 q * law z.1 (0,w.2) q
  map_add' u w := by
    ext q
    simp [law,sum_add_distrib]
    ring
  map_smul' a w := by
    ext q
    simp [law,← mul_sum]
    ring

variable (p : Full n)

def expandCore : Core p S →ₗ[ℝ] Aux n S where
  toFun w := (liftData p w.1,(liftData p (0,w.2)).2)
  map_add' u v := by
    refine Prod.ext (Prod.ext rfl ?_) ?_ <;> ext i j <;> simp [liftData] <;> split <;> simp
  map_smul' a w := by
    refine Prod.ext (Prod.ext rfl ?_) ?_ <;> ext i j <;> simp [liftData]

def model (z : Input n S) : Core p S →ₗ[ℝ] (Cell n S → ℝ) := (wide z).comp (expandCore p)

theorem formula (z : Input n S) (w : Core p S) (q : Cell n S) :
    model p z w q = prodCell z.1 q * (w.1.1 + ∑ i ∈ mask p S q, w.1.2 i +
      ell z.2 q * ∑ i ∈ mask p S q, w.2 i) := by
  change reduced p z.1 w.1 q + ell z.2 q * reduced p z.1 (0,w.2) q = _
  rw [reduced_apply,reduced_apply]
  dsimp only
  ring

theorem wide_poly (u : Aux n S) : PMap (fun z : Input n S => wide z u) := by
  apply poly_pi
  intro q
  have he : IsPoly (fun z : Input n S => ell z.2 q) :=
    IsPoly.sum univ (z:=fun i (x : Input n S) => x.2 i (q i))
      fun i _ => .linear (show Input n S →ₗ[ℝ] ℝ from
        { toFun := fun z => z.2 i (q i), map_add' := by intros; rfl, map_smul' := by intros; rfl })
  exact ((law_poly u.1).comp PMap.fst (LinearMap.proj q)).add
    (he.mul ((law_poly (0,u.2)).comp PMap.fst (LinearMap.proj q)))

theorem model_poly (u : Core p S) : PMap (fun z : Input n S => model p z u) :=
  wide_poly (expandCore p u)

end RankCompetition.TR05.Group.Mixed

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Basic

namespace KSFinal
namespace CompleteLimit

open Set

variable {G V M : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V] [AddCommGroup M]
variable {S : AddSubgroup M}

/-- A signed intersection pairing, an isotropic torus and one local
Picard--Lefschetz transformation. The sphere and sign have been chosen
so the coefficient of the sphere on the torus is one. -/
structure Pair (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] where
  torus : V
  sphere : V
  wind : G
  q : V →+ V →+ ℤ
  equiv : ∀ (g : G) (x y : V), q (g • x) (g • y) = q x y
  step : ∀ x : V, wind • x = x + q x sphere • sphere
  once : q torus sphere = 1
  flat : q torus torus = 0
  spans : torus ∈ AddSubgroup.closure (Set.range fun g : G ↦ g • sphere)

namespace Pair
variable (R : Pair G V)

def van : AddSubgroup V := AddSubgroup.closure (Set.range fun g : G ↦ g • R.sphere)

theorem wind_torus : R.wind • R.torus = R.torus + R.sphere := by
  rw [R.step, R.once, one_zsmul]

theorem two_reads (g : G) :
    g • R.sphere = (g * R.wind) • R.torus - g • R.torus := by
  rw [mul_smul, R.wind_torus, smul_add]
  exact (add_sub_cancel_left _ _).symm

theorem stable {v : V} (hv : v ∈ R.van) (g : G) : g • v ∈ R.van := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h,rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨g*h,mul_smul g h R.sphere⟩
  | zero => rw [smul_zero]; exact R.van.zero_mem
  | add _ _ _ _ ih jk => rw [smul_add]; exact R.van.add_mem ih jk
  | neg _ _ ih => rw [smul_neg]; exact R.van.neg_mem ih

theorem lattice :
    R.van = AddSubgroup.closure (Set.range fun g : G ↦ g • R.torus) := by
  unfold van
  apply le_antisymm <;> rw [AddSubgroup.closure_le]
  · rintro _ ⟨g,rfl⟩
    change g • R.sphere ∈ AddSubgroup.closure (Set.range fun h : G ↦ h • R.torus)
    rw [R.two_reads g]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨_,rfl⟩)
      (AddSubgroup.subset_closure ⟨_,rfl⟩)
  · rintro _ ⟨g,rfl⟩
    exact R.stable R.spans g

end Pair

end CompleteLimit
end KSFinal

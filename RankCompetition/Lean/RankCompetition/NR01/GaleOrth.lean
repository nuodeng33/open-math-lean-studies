module

public import RankCompetition.NR01.GaleFlagPlane

/-!
Evaluation on the opposite space has rank three, and its kernel contains no nonzero vector supported on at most six labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice

variable {V W : Submodule ℝ E} {a b c d p q h z : E}

def restrictTo (W : Submodule ℝ E) : E →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
  { toFun := fun x => (represent x).comp W.subtype
    map_add' := by intro x y; rw [map_add,LinearMap.add_comp]
    map_smul' := by intro r x; rw [map_smul,LinearMap.smul_comp];rfl }

theorem restrict_eq_zero :
    restrictTo W z = 0 ↔ z ∈ Perp W := by
  constructor
  · intro he y hy
    exact DFunLike.congr_fun he (⟨y,hy⟩ : W)
  intro hz
  exact LinearMap.ext fun y => hz y.val y.property

theorem small_annihilator (g : General W) (hz : z ∈ Perp W)
    (hs : (support z).card ≤ 6) : z = 0 := by
  obtain ⟨u,hu⟩ := g.partial hs (fun i => z i.val)
  have ht : weight z z = 0 := by
    rw [← (show weight z u.val = 0 from hz _ u.property)]
    rw [weight_apply,weight_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ support z
    · have he : u.val i = z i := congrFun hu ⟨i,hi⟩
      rw [he]
    have he : z i = 0 := not_not.mp (mt mem_support.mpr hi)
    rw [he,zero_mul,zero_mul]
  rw [weight_apply] at ht
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (z i))).mp ht
  exact funext fun i => mul_self_eq_zero.mp (he _ (mem_univ i))

theorem plane_rank (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6)
    (hf : Perp V ≤ W) :
    finrank ℝ (V.map (restrictTo W)) = 3 := by
  have he := dim_map V (restrictTo W)
  have hk : (restrictTo W).ker = Perp W := by
    ext x
    exact restrict_eq_zero
  rw [hk,inf_eq_right.mpr (opposite hf),hV] at he
  have hx := perp_dim W
  omega

end RankCompetition.NR01.Gale.Flag

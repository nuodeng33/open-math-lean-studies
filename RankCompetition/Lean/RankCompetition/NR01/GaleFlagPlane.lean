module

public import RankCompetition.NR01.GaleFlagCycle
public import RankCompetition.NR01.OddDual

/-!
# The three-dimensional space of pairings
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

theorem symmetry (x y : E) : weight x y = weight y x := by
  rw [weight_apply,weight_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def represent : E →ₗ[ℝ] Module.Dual ℝ E where
  toFun := weight
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,weight_apply,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,RingHom.id_apply,weight_apply,Pi.smul_apply,
      smul_eq_mul,mul_assoc,mul_sum]

theorem represent_bijective : Function.Bijective represent := by
  have hi : Function.Injective represent := by
    intro a b he
    funext i
    have h : weight a (Pi.single i 1) = weight b (Pi.single i 1) :=
      DFunLike.congr_fun he _
    simpa [weight_apply,Pi.single_apply] using h
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq.symm)).mp hi⟩

theorem perp_dim (V : Submodule ℝ E) : finrank ℝ V + finrank ℝ (Perp V) = 9 := by
  let e := LinearEquiv.ofBijective represent represent_bijective
  have he : (Perp V).map e.toLinearMap = V.dualAnnihilator := by
    ext f
    rw [Submodule.mem_map,V.mem_dualAnnihilator]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    intro h
    obtain ⟨x,rfl⟩ := e.surjective f
    exact ⟨x,h,rfl⟩
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [← he,← (e.submoduleMap (Perp V)).finrank_eq,finrank_pi,Fintype.card_fin] at h
  exact h

theorem double_perp (V : Submodule ℝ E) : Perp (Perp V) = V := by
  have hs : V ≤ Perp (Perp V) := by
    intro x hx y hy
    rw [symmetry]
    exact hy _ hx
  exact (Submodule.eq_of_le_of_finrank_le hs (by
    have := perp_dim V
    have := perp_dim (Perp V)
    omega)).symm

theorem opposite (h : Perp V ≤ W) : Perp W ≤ V := by
  conv_rhs => rw [← double_perp V]
  intro x hx y hy
  exact hx _ (h hy)

def evaluate (W : Submodule ℝ E) (v c : E) : E →ₗ[ℝ] (Seats W v c → ℝ) :=
  LinearMap.pi fun y => weight y.val

theorem evaluate_apply (x : E) (y : Seats W v c) :
    evaluate W v c x y = weight x y.val := symmetry _ _

theorem plane_bound (h : Perp V ≤ W) (hw : Anchor W v c)
    (hd : finrank ℝ V = 6) (hd' : finrank ℝ W = 6) :
    finrank ℝ (V.map (evaluate W v c)) ≤ 3 := by
  have hsub : Perp W ≤ V ⊓ (evaluate W v c).ker := by
    intro x hx
    refine ⟨opposite h hx,LinearMap.mem_ker.mpr ?_⟩
    funext y
    rw [evaluate_apply]
    exact hx _ ((hw.feasible _).mp y.property.1).1
  have h1 := Submodule.finrank_mono hsub
  have h2 := dim_map V (evaluate W v c)
  have h3 := perp_dim W
  omega


end RankCompetition.NR01.Gale.Flag

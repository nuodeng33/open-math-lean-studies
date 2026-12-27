module

public import RankCompetition.NR01.GaleVisible
public import RankCompetition.NR01.GaleFlagPair

/-!
A change of coordinates and its transpose inverse preserve the annihilator inclusion, and give positive representatives after a scalar normalization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

theorem anchor_scale (hV : x ∈ V) (h : Positive x) (h' : Positive u) :
    Anchor V u ((weight u x)⁻¹ • x) := by
  have he : x ≠ 0 := fun hz => (h 0).ne' (congrFun hz _)
  have hp := dot_pos h' (fun i => (h i).le) he
  exact ⟨V.smul_mem _ hV,fun i => mul_pos (inv_pos.mpr hp) (h i),h',
    by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']⟩

theorem scale_feasible (h : Anchor V u b)
    (hx : x ∈ V) (hp : Positive x) :
    Feasible (tangent V u) b ((weight u x)⁻¹ • x) := by
  have ht := anchor_scale hx hp h.2.2.1
  exact (h.feasible _).mpr ⟨ht.1,fun i => (ht.2.1 i).le,ht.2.2.2⟩

theorem map_iff (A : E ≃ₗ[ℝ] E) (V : Submodule ℝ E) (x : E) :
    A x ∈ V.map A.toLinearMap ↔ x ∈ V :=
  ⟨fun hx => by
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hx
    exact A.injective he ▸ hw,fun hx => Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem mapped_dim (A : E ≃ₗ[ℝ] E) (V : Submodule ℝ E) :
    finrank ℝ (V.map A.toLinearMap) = finrank ℝ V := by
  have h := dim_map V A.toLinearMap
  rw [LinearMap.ker_eq_bot.mpr A.injective,inf_bot_eq,finrank_bot,add_zero] at h
  exact h

variable {A B : E ≃ₗ[ℝ] E}

def Dual (A B : E ≃ₗ[ℝ] E) := ∀ x y, weight (A x) (B y) = weight x y

theorem Dual.symm (ha : Dual A B) : Dual B A := by
  intro x y
  rw [dot_swap,ha,dot_swap]

theorem Dual.perp (ha : Dual A B) (hf : Perp V ≤ W) :
    Perp (V.map A.toLinearMap) ≤ W.map B.toLinearMap := by
  intro z hz
  obtain ⟨y,rfl⟩ := B.surjective z
  rw [map_iff]
  apply hf
  intro x hx
  rw [← ha.symm y x]
  exact hz _ ((map_iff A V x).mpr hx)

end RankCompetition.NR01.Gale.Flag

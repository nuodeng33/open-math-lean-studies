module

public import RankCompetition.TR05.Confluent

/-!
Replace an auxiliary scalar marker by a physical cubic column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable (C : Chart K Q)
variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
variable [Fintype K] [Fintype Q] {S : Finset P} {i : P} {z : Nodes P Y K}

def restore (S : Finset P) (i : P) (z : Nodes P Y K) :
    Weights P Y K →ₗ[ℝ] (Q → ℝ) × (P → ℝ) where
  toFun w := (columns C S z w + (w.1 i).2.1 • cubic C (z.1 i),marks (S.erase i) w)
  map_add' a b := by
    simp [add_smul]
    abel
  map_smul' a b := by simp [smul_add,smul_smul]

omit [Fintype K] [Fintype Q] in
theorem restore_apply (S : Finset P) (i : P) (z : Nodes P Y K) (w : Weights P Y K) :
    restore C S i z w = (columns C S z w + (w.1 i).2.1 • cubic C (z.1 i),
      marks (S.erase i) w) := rfl

omit [Fintype K] [Fintype Q] in
theorem restore_injective (hz : Good C S z)
    (hc : cubic C (z.1 i) ∉ (columns C S z).range) :
    Function.Injective (restore C S i z) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w h
  rw [restore_apply] at h
  obtain ⟨ha,hm⟩ := Prod.mk.inj h
  have he : (w.1 i).2.1 = 0 := by
    by_contra hn
    apply hc
    have hb : (w.1 i).2.1 • cubic C (z.1 i) ∈ (columns C S z).range := by
      rw [eq_neg_of_add_eq_zero_right ha]
      exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
    simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using
      Submodule.smul_mem _ ((w.1 i).2.1)⁻¹ hb
  rw [he,zero_smul,add_zero] at ha
  apply hz
  rw [map_zero,augmented_apply,ha]
  refine Prod.ext rfl ?_
  ext j
  by_cases hj : j = i
  · simp [marks,hj,he]
  simpa [marks,hj] using congrFun hm j

end RankCompetition.TR05.Confluence

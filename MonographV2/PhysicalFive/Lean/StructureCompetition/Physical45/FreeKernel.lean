module

public import StructureCompetition.Physical45.FreeReadout

/-! NIL-PHYSICAL-44. The kernel modulo the four readouts is exact in both directions. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

open PencilSelection

theorem early_free {p : ℝ[X]} (hp : p ∈ early) (a b c : ℝ) :
    ∃ y : Center, y.a = a ∧ y.b = b ∧ y.c = c ∧ y.free = p := by
  obtain ⟨u,hu,d,rfl⟩ := mem_augment.mp hp
  obtain ⟨v,hv,e,rfl⟩ := mem_augment.mp hu
  obtain ⟨w,hw,f,rfl⟩ := mem_augment.mp hv
  obtain ⟨g,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨⟨a,b,c,g,f,e,d⟩,rfl,rfl,rfl,by simp [Center.free,smul_eq_C_mul]⟩

lemma active_on_free (y : Center) (τ : ℝ) : active y.a y.b y.c τ y.free = 0 := by
  funext i
  have h := slot_bounds i
  rw [active,y.free_expand]
  simp only [Center.t,map_add,map_smul,entry_row _ _ _ _ (show 0 < 45 by decide),
    entry_row _ _ _ _ (show 1 < 45 by decide),entry_row _ _ _ _ (show 2 < 45 by decide),
    entry_row _ _ _ _ (show 4 < 45 by decide)]
  simp [show slot i ≠ 0 by omega,show slot i ≠ 1 by omega,show slot i ≠ 2 by omega,h.2.2]

lemma active_early (a b c τ : ℝ) (hp : p ∈ early) : active a b c τ p = 0 := by
  obtain ⟨y,rfl,rfl,rfl,rfl⟩ := early_free hp a b c
  exact active_on_free y τ

theorem active_iff (a b c : ℝ) (hτ : τ ≠ 0) (hp : (p-q).natDegree ≤ 42) :
    active a b c τ p = active a b c τ q ↔ p-q ∈ early := by
  refine ⟨active_free hτ hp,fun h => ?_⟩
  exact sub_eq_zero.mp ((active_sub a b c τ p q).symm.trans (active_early a b c τ h))

end
end StructureCompetition.Physical45

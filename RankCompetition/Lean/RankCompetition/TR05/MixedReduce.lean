module

public import RankCompetition.TR05.MixedLog

/-!
Removing the pivot coordinates from both angular data vectors
does not change the full column span at any input.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group.Mixed

open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Group.Block
variable {d k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable (p : Full n)

def centered (w : Raw n S) (i : Coord p S) : ℝ := w i.1 i.2.val - w i.1 (p i.1)

theorem centered_sum (w : Raw n S) (q : Cell n S) :
    (∑ i ∈ mask p S q, centered p w i) = ell w q - ell w (origin p S) := by
  rw [sum_mask,ell,ell,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : q i = p i <;> simp [h,centered,origin]

def compress (z : Input n S) (u : Aux n S) : Core p S :=
  let a := ell u.2 (origin p S)
  ((u.1.1 + ell u.1.2 (origin p S) + a * ell z.2 (origin p S),
    centered p u.1.2 + a • centered p z.2), centered p u.2)

theorem compress_apply (z : Input n S) (u : Aux n S) :
    model p z (compress p z u) = wide z u := by
  funext q
  rw [formula]
  simp only [compress,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    centered_sum,wide,law,LinearMap.coe_mk,AddHom.coe_mk]
  unfold ell
  ring

theorem ranges (x : Fin k → Input n S) :
    (assemble wide x).range = (assemble (model p) x).range := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    refine ⟨fun i => compress p (x i) (u i),?_⟩
    simp only [assemble_apply,compress_apply]
  rintro _ ⟨u,rfl⟩
  exact ⟨fun i => expandCore p (u i),rfl⟩

end RankCompetition.TR05.Group.Mixed

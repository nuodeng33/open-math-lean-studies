module

public import RankCompetition.TR05.TwoLimits
public import RankCompetition.TR05.SpanLimit

/-!
The tangent, polar and third derivative columns all belong to the
limiting span of the two ordinary tangents at actual separated points.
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

def ordinary (x v : Pt K) (t : ℝ) := splitpair C (x,t • v)

variable (x v : Pt K)

omit [Fintype K] [Fintype Q] in
theorem ordinary_left (t : ℝ) (u : Tang K) :
    tangent C x u ∈ (ordinary C x v t).range :=
  ⟨(u,0),by simp only [ordinary,splitpair_apply,map_zero,add_zero]⟩

omit [Fintype K] [Fintype Q] in
theorem ordinary_right (t : ℝ) (u : Tang K) :
    tangent C (x+t • v) u ∈ (ordinary C x v t).range :=
  ⟨(0,u),by simp only [ordinary,splitpair_apply,map_zero,zero_add]⟩

omit [Fintype K] [Fintype Q] in
theorem ordinary_der (t : ℝ) (w : Pt K) :
    C.der x w ∈ (ordinary C x v t).range ∧
    C.der (x+t • v) w ∈ (ordinary C x v t).range := by
  simpa only [tangent_apply,zero_smul,zero_add] using
    And.intro (ordinary_left C x v t (0,w)) (ordinary_right C x v t (0,w))

theorem doublet_attainable (u : Duo K) :
    doublet C (x,v) u ∈ attainable (ordinary C x v) := by
  rw [doublet_apply]
  refine Submodule.add_mem _ (steady fun t => ordinary_left C x v t _) ?_
  refine ⟨_,polar_limit C x v u.2.2,Eventually.of_forall fun t => ?_⟩
  obtain ⟨h₁,h₂⟩ := ordinary_der C x v t u.2.2
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h₂ h₁)

theorem cubic_attainable :
    cubic C (x,v) ∈ attainable (ordinary C x v) := by
  refine ⟨_,cubic_limit C x v,Eventually.of_forall fun t => ?_⟩
  obtain ⟨h₁,h₂⟩ := ordinary_der C x v t v
  have h₃ : C.val x ∈ (ordinary C x v t).range := by
    simpa [tangent_apply] using ordinary_left C x v t (1,0)
  have h₄ : C.val (x+t • v) ∈ (ordinary C x v t).range := by
    simpa [tangent_apply] using ordinary_right C x v t (1,0)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ h₂ h₁))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ h₄ h₃)))

end RankCompetition.TR05.Confluence

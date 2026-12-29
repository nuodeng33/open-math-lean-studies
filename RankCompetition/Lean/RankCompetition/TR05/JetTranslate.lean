module

public import RankCompetition.TR05.JetStreams
public import RankCompetition.TR05.JetForced

/-!
The ordinary translation of a path transports both the radial and angular coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q : Type} [DecidableEq K] [Fintype K] (H : Chart K Q)
    (U : Submodule ℝ (Q → ℝ)) (q l : ℕ) (p : K → ℝ[X])

def lengths (K : Type) (q l : ℕ) : Option K → ℕ
  | none => l
  | some _ => q

def tracks : Option K → Q → ℝ[X]
  | none => basePoly H.mask p
  | some k => anglePoly H.mask p k

def shift (p : K → ℝ[X]) (t : ℝ) (k : K) := taylor t (p k)

omit [Fintype K] in
theorem move_value (t : ℝ) :
    rolling (tracks H p none) t = term (basePoly H.mask (shift p t)) :=
  (turn H p t).symm

omit [Fintype K] in
theorem move_part (k : K) (t : ℝ) :
    rolling (tracks H p (some k)) t = term (anglePoly H.mask (shift p t) k) := by
  funext j z
  change (taylor t (anglePoly H.mask p k z)).coeff j = _
  simp only [term,anglePoly,shift]
  split
  · exact congrArg (fun f : ℝ[X] => f.coeff j) (map_prod (taylorAlgHom t) p _)
  rw [map_zero]

def translateFrame := motion U (lengths K q l) (tracks H p)

theorem translateFrame_range (t : ℝ) :
    (translateFrame H U q l p t).range = window H U q l (shift p t) := by
  apply le_antisymm
  · rw [translateFrame,motion,LinearMap.range_coprod,Fintype.range_linearCombination,
      Submodule.range_subtype]
    refine sup_le (old_window ..) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨_|k,j⟩,rfl⟩
    · rw [streams,move_value]
      exact window_base _ _ _ _ _ j.isLt
    rw [streams,move_part]
    exact window_angle _ _ _ _ _ _ j.isLt
  refine window_le _ _ _ _ _ ?_ ?_ ?_
  · rw [translateFrame,motion,LinearMap.range_coprod,Submodule.range_subtype]
    exact le_sup_left
  · intro j hj
    rw [← move_value]
    exact motion_member U (lengths K q l) (tracks H p) t none hj
  intro k j hj
  rw [← move_part]
  exact motion_member U (lengths K q l) (tracks H p) t (some k) hj

end RankCompetition.TR05.Jet

module

public import RankCompetition.TR05.JetColor
public import RankCompetition.TR05.JetRowOpen

/-!
Every assigned component embeds as a separate coordinate of the projected frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J I : Type} {E : Chart H R} {A : Chart K Q}
    (s : Band.Split E A J) [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq J] [DecidableEq K] [DecidableEq H] [Fintype I]
    (b : I → ℕ) (c : I → J) (p : I → K → ℝ[X])

def fiber (c : I → J) (a : J) := univ.filter fun i => c i = a

def family (i : I) := paintPoly s (c i) (p i)

def front := (room E.mask (family s c p) b).map (routes s)

theorem image_row (hb : ∀ i, 0 < b i) (a : J) :
    rowSpace A b (fiber c a) p ≤
      (front s b c p).comap (LinearMap.single ℝ (fun _ : J => Q → ℝ) a) := by
  apply sup_le
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,z⟩,rfl⟩
    have hi : c i = a := (mem_filter.mp i.property).2
    cases z with
    | none =>
      refine ⟨_,base_in E.mask (family s c p) b i (hb i),?_⟩
      exact (color_value s (c i) (p i) 0).trans (by rw [hi];rfl)
    | some z =>
      obtain ⟨k,j⟩ := z
      refine ⟨_,diff_in E (family s c p) i (s.place (Pi.single k 1))
        (show j.val < b i from j.isLt),?_⟩
      exact (color_angular s (c i) (p i) k j.val).trans (by rw [hi];rfl)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨_,Submodule.add_mem _ (base_in E.mask (family s c p) b i j.isLt)
    (diff_in E (family s c p) i (turnDir s (c i) a) j.isLt),?_⟩
  exact color_neighbor s (c i) a (p i) j.val

end RankCompetition.TR05.Jet

module

public import RankCompetition.TR05.JetPlacement
public import RankCompetition.TR05.JetCenter

/-!
The limiting space contains every initial angular direction in every row used by the block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Confluence
variable {K Q H R J I : Type} {E : Chart H R} {A : Chart K Q} {b : I → ℕ}
    [DecidableEq J] (s : Band.Split E A J) (D : Placement b J)
    [Fintype K] [Fintype H] [Fintype Q] [Fintype R]
    [DecidableEq H] [DecidableEq K] (p : I → K → ℝ[X])

def limiting := special (fun t : ℝ => projected s D p t⁻¹)

theorem extreme (i : I) (j : Fin (b i)) (k : K) :
    reversed (D.home i) (D.row i) (anglePoly A.mask (p i) k) j 0 ∈ limiting s D p := by
  refine isolate_direction _ _ _ _ _ fun t _ => ?_
  exact ⟨_,diff_in E (chartSeries s D p t⁻¹) i (s.place (Pi.single k 1)) j.isLt,
    assigned_partials (D.home i) (D.row i) t⁻¹ s (p i) k j.val⟩

theorem initial_partial (i : I) (hi : 0 < b i) (k : K) :
    Pi.single (D.home i) (term (anglePoly A.mask (p i) k) 0) ∈ limiting s D p := by
  let z : Fin (b i) := ⟨0,hi⟩
  have hh := extreme s D p i z k
  rw [reversed_zero,D.first i z rfl,contrast,sub_self,add_zero] at hh
  simpa only [show z.val = 0 from rfl,pow_zero,one_smul] using hh

theorem spread_partial (i : I) (j : Fin (b i)) (k : K) :
    Pi.single (D.row i j) (term (anglePoly A.mask (p i) k) 0) ∈ limiting s D p := by
  have hi := initial_partial s D p i (Nat.zero_lt_of_lt j.isLt) k
  by_cases he : j.val = 0
  · rw [D.first i j he]; exact hi
  have hh := extreme s D p i j k
  rw [reversed_zero,zero_pow he,zero_smul,zero_add,contrast] at hh
  exact (Submodule.sub_mem_iff_left _ hi).mp hh

variable [Fintype I]

def participants (a : J) := univ.filter fun i => ∃ j, D.row i j = a

def radialCount (a : J) (i : I) := b i + if D.home i = a then 1 else 0

theorem partial_row (a : J) :
    pool A (activeDepth (participants D a)) (radialCount D a) p ≤
      (limiting s D p).comap (LinearMap.single ℝ (fun _ : J => Q → ℝ) a) := by
  refine iSup_le fun i => window_le _ _ _ _ _ bot_le ?_ ?_
  · intro j hj
    change Pi.single a (term (basePoly A.mask (p i)) j) ∈ limiting s D p
    apply constant_in
    intro t _
    by_cases he : D.home i = a
    · subst a
      exact at_home _ _ _ _ i (by simp [radialCount] at hj; omega)
    exact each_value _ _ _ _ i a (by simpa [radialCount,he] using hj)
  intro k j hj
  by_cases he : i ∈ participants D a
  · have hz : j = 0 := by simp [activeDepth,he] at hj;omega
    obtain ⟨v,hv⟩ := (mem_filter.mp he).2
    subst a j
    exact spread_partial s D p i v k
  simp [activeDepth,he] at hj

end RankCompetition.TR05.Jet

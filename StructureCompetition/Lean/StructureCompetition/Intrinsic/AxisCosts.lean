module

public import StructureCompetition.Intrinsic.CubicJump
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact errors from witnesses on the unit sphere for the two coordinate axes. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Axes
open Metric
abbrev J := Fin 2
variable {X : Type} [NormedAddCommGroup X] [ProperSpace X] {A : J → Set X} {d : ℝ}

theorem costs (hz : ∀ i, 0 ∈ A i)
    (fixed : ∀ i, ∃ x ∈ sphere (0:X) 1, ∀ y ∈ A i, 1 ≤ dist x y)
    (upper : ∀ x ∈ sphere (0:X) 1, ∃ i, ∃ y ∈ A i, dist x y ≤ d)
    (lower : ∃ x ∈ sphere (0:X) 1, ∀ i, ∀ y ∈ A i, d ≤ dist x y) :
    W A (sphere (0:X) 1) 1 = 1 ∧ W_inf A (sphere (0:X) 1) = d ∧
      Gamma A (sphere (0:X) 1) = 1-d := by
  let K := sphere (0:X) 1
  obtain ⟨u,hu,low⟩ := lower
  have hn : K.Nonempty := ⟨u,hu⟩
  have hc : IsCompact K := isCompact_sphere _ _
  have one : W A K 1 = 1 := by
    apply le_antisymm
    · apply (W_le_menuErr A hc hn {0} (Finset.singleton_nonempty _) (by simp)).trans
      rw [menuErr_le_iff _ hn _ _ _ hc]
      intro x hx
      simp only [menuPointErr,Finset.inf'_singleton,strategyErr_eq_infDist_S]
      exact (infDist_le_dist_of_mem (hz 0)).trans_eq hx
    apply le_csInf (W_set_nonempty _ K le_rfl)
    rintro _ ⟨T,ht,hcard,rfl⟩
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr ht))
    obtain ⟨x,hx,h⟩ := fixed i
    apply le_trans _ (menuPointErr_le_menuErr _ hc _ ht hx)
    simp only [menuPointErr,Finset.inf'_singleton,strategyErr_eq_infDist_S]
    exact (le_infDist ⟨0,hz i⟩).mpr fun {_} hy => h _ hy
  have inf : W_inf A K = d := by
    obtain ⟨x,hx,h,maximal⟩ := exists_max_infDist_globalClosure A hc hn
    apply le_antisymm
    · obtain ⟨i,y,hy,le⟩ := upper x hx
      rw [← h,globalClosure,infDist_closure]
      exact (infDist_le_dist_of_mem (mem_iUnion.mpr ⟨i,hy⟩)).trans le
    apply le_trans _ (maximal u hu)
    rw [globalClosure,infDist_closure]
    refine (le_infDist ⟨0,mem_iUnion.mpr ⟨0,hz 0⟩⟩).mpr ?_
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact low i y hi
  exact ⟨one,inf,congrArg₂ (· - ·) one inf⟩

end Axes

end
end StructureCompetition.Intrinsic

import ProfilesCover

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

variable [TotallyDisconnectedSpace U]

theorem denied (g : ¬served S j) (hj : 1 ≤ j) :
    W_M (out S) (tests I) j = 1 := by
  apply le_antisymm (below S hj)
  apply le_csInf (W_set_nonempty (span S) (tests I) hj)
  rintro _ ⟨V,hV,w,rfl⟩
  obtain ⟨i,hi⟩ := gap g V w
  apply le_trans _ (menuPointErr_le_menuErr (span S) (compact I) V hV
    (show unit i ∈ tests I from Set.mem_range_self i))
  exact (Finset.le_inf'_iff hV _).mpr (fun c hc => cell_miss c (hi c hc))

def cost (S : U → Set I) (j : ℕ) : ℝ :=
  if served S j then 0 else 1

theorem binary (S : U → Set I) (hj : 1 ≤ j) :
    W_M (out S) (tests I) j = cost S j := by
  unfold cost
  split
  · exact hit ‹_› hj
  · exact denied ‹_› hj

end Profiles

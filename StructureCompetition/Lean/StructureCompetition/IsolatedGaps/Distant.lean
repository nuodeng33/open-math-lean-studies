module

public import StructureCompetition.IsolatedGaps.RegularSlopes

/-! Two distinct regular slopes at every sufficiently distant triple in a fixed high block. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

def fourSlopes : Finset ℝ := {-2,-1,1,2}
def lowPeak (Y : ℝ[X]) := max |Y.coeff 3| (max |Y.coeff 4| |Y.coeff 5|)

variable {Y : ℝ[X]} {z g : ℝ}

theorem distant_two (h : Head .eight Y z 1 g)
    (hfar : 3*Real.sqrt (4-z) < lowPeak Y) :
    ∃ a ∈ fourSlopes, ∃ b ∈ fourSlopes, a < 0 ∧ 0 < b ∧ RegularHit a Y ∧ RegularHit b Y := by
  have hr := Real.sqrt_nonneg (4-z)
  have hn : RegularHit (-1) Y ∨ RegularHit (-2) Y := by
    by_contra! hf
    have hh := two_failures h hf.1 hf.2 (by norm_num)
    norm_num at hh
    rw [lowPeak,lt_max_iff,lt_max_iff] at hfar
    rcases hfar with h|h|h <;> linarith
  have hp : RegularHit 1 Y ∨ RegularHit 2 Y := by
    by_contra! hf
    have hh := two_failures h hf.1 hf.2 (by norm_num)
    norm_num at hh
    rw [lowPeak,lt_max_iff,lt_max_iff] at hfar
    rcases hfar with h|h|h <;> linarith
  rcases hn with hn|hn <;> rcases hp with hp|hp
  · exact ⟨-1,by simp [fourSlopes],1,by simp [fourSlopes],by norm_num,by norm_num,hn,hp⟩
  · exact ⟨-1,by simp [fourSlopes],2,by simp [fourSlopes],by norm_num,by norm_num,hn,hp⟩
  · exact ⟨-2,by simp [fourSlopes],1,by simp [fourSlopes],by norm_num,by norm_num,hn,hp⟩
  exact ⟨-2,by simp [fourSlopes],2,by simp [fourSlopes],by norm_num,by norm_num,hn,hp⟩

lemma RegularHit.fixed {t : ℝ} (h : RegularHit t Y) : FixedHit t Y := by
  obtain ⟨b,hb,s,_,he⟩ := h
  exact ⟨b,hb,s,he⟩

theorem slope_miss_bound (h : Head .eight Y z 1 g)
    (hm : ∀ a ∈ fourSlopes, ¬ FixedHit a Y) : lowPeak Y ≤ 3*Real.sqrt (4-z) := by
  by_contra! hf
  obtain ⟨a,ha,_,_,_,_,hr,_⟩ := distant_two h hf
  exact hm a ha hr.fixed

lemma no_fixed_center (t : ℝ) : ¬FixedHit t (header .eight 3 1) := by
  rw [fixed_iff t (header_rows .eight 3 1),residue56,tail,sub_self,(slope_rule t).at_zero,normSq_zero]
  norm_num

end

end StructureCompetition.IsolatedGaps

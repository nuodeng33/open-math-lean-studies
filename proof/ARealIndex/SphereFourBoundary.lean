module

public import ARealIndex.SphereBoundaryLine
public import Mathlib.Data.Set.Card

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set
noncomputable section
variable (d : Input ℝ)

def axPlus : ℝ × ℝ := (1,0)
def axMinus : ℝ × ℝ := (-1,0)
def simplePlus (sg : ℝ) := chordPoint (lineA d sg) (lineB d) (lineC d) 1
def simpleMinus (sg : ℝ) := chordPoint (lineA d sg) (lineB d) (lineC d) (-1)

theorem sign_two (s : ℝ) (h : s^2=1) : s=1 ∨ s=-1 := by
  have H : (s-1)*(s+1)=0 := by nlinarith only [h]
  exact (mul_eq_zero.mp H).imp (fun hh=>by linarith) (fun hh=>by linarith)

theorem chord_axis_nonzero (h : d.General) (sg c : ℝ) (hsg : sg^2=1) (hc : c^2=1) :
    lineA d sg+lineB d*c ≠ 0 := by
  rcases sign_two sg hsg with rfl|rfl <;> rcases sign_two c hc with rfl|rfl
  all_goals
    unfold lineA lineB
    split
    all_goals intro hz; first | exact h.p (by linarith) | exact h.q (by linarith)

theorem chord_nonaxis (h : d.General) (sg : ℝ) (hsg : sg^2=1)
    (v : ℝ × ℝ) (hv : v.1^2+v.2^2=1) (hl : lineA d sg+lineB d*v.1+lineC d*v.2=0) :
    v.2≠0 := by
  intro hz
  have hc : v.1^2=1 := by simpa [hz] using hv
  exact chord_axis_nonzero d h sg v.1 hsg hc (by simpa [hz] using hl)

theorem boundary_four_set (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    {v : ℝ × ℝ | v.1^2+v.2^2=1 ∧ boundaryCircleVal d sg v=0} =
      ({axPlus,axMinus,simplePlus d sg,simpleMinus d sg} : Set (ℝ × ℝ)) := by
  have hgap := line_gap_pos d h sg hsg
  ext v
  constructor
  · rintro ⟨hv,hz⟩
    have hh := (boundary_as_chord d h sg hsg v hv).mp hz
    rcases hh with haxis|hline
    · have hc : v.1^2=1 := by simpa [haxis] using hv
      rcases sign_two v.1 hc with hp|hm
      · left
        exact Prod.ext hp haxis
      · right; left
        exact Prod.ext hm haxis
    · rcases chord_complete (lineA d sg) (lineB d) (lineC d) hgap v hv hline with hp|hm
      · right; right; left
        exact hp
      · right; right; right
        exact hm
  · intro hv
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have hn : axPlus.1^2+axPlus.2^2=1 := by norm_num [axPlus]
      exact ⟨hn,(boundary_as_chord d h sg hsg axPlus hn).2 (Or.inl rfl)⟩
    · have hn : axMinus.1^2+axMinus.2^2=1 := by norm_num [axMinus]
      exact ⟨hn,(boundary_as_chord d h sg hsg axMinus hn).2 (Or.inl rfl)⟩
    · obtain ⟨hn,hl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) 1 hgap (by norm_num)
      exact ⟨hn,(boundary_as_chord d h sg hsg _ hn).2 (Or.inr hl)⟩
    · obtain ⟨hn,hl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) (-1) hgap (by norm_num)
      exact ⟨hn,(boundary_as_chord d h sg hsg _ hn).2 (Or.inr hl)⟩

theorem boundary_four_card (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ({v : ℝ × ℝ | v.1^2+v.2^2=1 ∧ boundaryCircleVal d sg v=0}:Set (ℝ × ℝ)).ncard=4 := by
  have hgap := line_gap_pos d h sg hsg
  obtain ⟨hp,hpl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) 1 hgap (by norm_num)
  obtain ⟨hm,hml⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) (-1) hgap (by norm_num)
  have hp2 : (simplePlus d sg).2≠0 := chord_nonaxis d h sg hsg _ hp hpl
  have hm2 : (simpleMinus d sg).2≠0 := chord_nonaxis d h sg hsg _ hm hml
  have hpm : simplePlus d sg≠simpleMinus d sg := chord_distinct _ _ _ hgap
  have h1 : axPlus≠axMinus := by intro hz; have H := congrArg Prod.fst hz; norm_num [axPlus,axMinus] at H
  have h2 : axPlus≠simplePlus d sg := fun hz=>hp2 (congrArg Prod.snd hz.symm)
  have h3 : axPlus≠simpleMinus d sg := fun hz=>hm2 (congrArg Prod.snd hz.symm)
  have h4 : axMinus≠simplePlus d sg := fun hz=>hp2 (congrArg Prod.snd hz.symm)
  have h5 : axMinus≠simpleMinus d sg := fun hz=>hm2 (congrArg Prod.snd hz.symm)
  rw [boundary_four_set d h sg hsg]
  simp [Set.ncard_insert_of_notMem,h1,h2,h3,h4,h5,hpm]

end
end MultiplicationBudget.ARealIndex.Sphere

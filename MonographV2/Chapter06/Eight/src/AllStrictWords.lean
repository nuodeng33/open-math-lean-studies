import Sec5All32
import RestoredHistories56
import StrictPaths0
import StrictPaths1
import StrictPaths2
import StrictPaths3
import StrictPaths4
import StrictPaths5
namespace MF25.ChapterSix.PhysicalWord
open Set Polynomial StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps MF25.DoubleOrbit.Chart MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets MF25.ChapterSix.OpenRanks
noncomputable section
set_option maxRecDepth 32768
def hword : HLabel→GateWord
  | .h17 => Path17.strictWord
  | .h18 => Path18.strictWord
  | .h22 => Path22.strictWord
  | .h23 => Path23.strictWord
  | .h24 => Path24.strictWord
  | .h25 => Path25.strictWord
  | .h28 => Path28.strictWord
  | .h29 => Path29.strictWord
  | .h30 => Path30.strictWord
  | .h31 => Path31.strictWord
  | .h35 => Path35.strictWord
  | .h36 => Path36.strictWord
  | .h37 => Path37.strictWord
  | .h38 => Path38.strictWord
  | .h39 => Path39.strictWord
  | .h40 => Path40.strictWord
  | .h41 => Path41.strictWord
  | .h42 => Path42.strictWord
  | .h43 => Path43.strictWord
  | .h44 => Path44.strictWord
  | .h46 => Path46.strictWord
theorem hguard (l:HLabel) (v:Params) (h:horizontalExactDegrees l v) :
  (horizontalOutput l v).natDegree=56 ∧ ∃ V,GateHistory (hword l) V ∧ horizontalOutput l v∈V := by
  cases l with
  | h17 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path17.exact_gate_history v a b c d e f g h'⟩
  | h18 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path18.exact_gate_history v a b c d e f g h'⟩
  | h22 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path22.exact_gate_history v a b c d e f g h'⟩
  | h23 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path23.exact_gate_history v a b c d e f g h'⟩
  | h24 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path24.exact_gate_history v a b c d e f g h'⟩
  | h25 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path25.exact_gate_history v a b c d e f g h'⟩
  | h28 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path28.exact_gate_history v a b c d e f g h'⟩
  | h29 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path29.exact_gate_history v a b c d e f g h'⟩
  | h30 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path30.exact_gate_history v a b c d e f g h'⟩
  | h31 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path31.exact_gate_history v a b c d e f g h'⟩
  | h35 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path35.exact_gate_history v a b c d e f g h'⟩
  | h36 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path36.exact_gate_history v a b c d e f g h'⟩
  | h37 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path37.exact_gate_history v a b c d e f g h'⟩
  | h38 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path38.exact_gate_history v a b c d e f g h'⟩
  | h39 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path39.exact_gate_history v a b c d e f g h'⟩
  | h40 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path40.exact_gate_history v a b c d e f g h'⟩
  | h41 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path41.exact_gate_history v a b c d e f g h'⟩
  | h42 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path42.exact_gate_history v a b c d e f g h'⟩
  | h43 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path43.exact_gate_history v a b c d e f g h'⟩
  | h44 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path44.exact_gate_history v a b c d e f g h'⟩
  | h46 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path46.exact_gate_history v a b c d e f g h'⟩
theorem hopen (l:HLabel) : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U⊆{x|word56 (hword l) x} := by
  obtain ⟨U,ho,hn,h⟩ := horizontal_exact_history_open l
  refine ⟨U,ho,hn,?_⟩
  rintro y hy
  obtain ⟨v,hd,eq,_⟩:=h y hy
  obtain ⟨dp,V,tr,hp⟩:=hguard l v hd
  have he : make y=horizontalOutput l v := by
    rw [←eq];exact make_inv (Nat.lt_succ_of_le dp.le)
  have ne : horizontalOutput l v≠0 := by intro hh;rw [hh,natDegree_zero] at dp;omega
  exact ⟨by rw [he,←dp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne,V,tr,he.symm ▸ hp⟩
def tword : TLabel→GateWord
  | .t32 => Tilt32.strictWord
  | .t45 => Tilt45.strictWord
  | .t47 => Tilt47.strictWord
  | .t48 => Tilt48.strictWord
  | .t49 => Tilt49.strictWord
  | .t52 => Tilt52.strictWord
  | .t53 => Tilt53.strictWord
  | .t54 => Tilt54.strictWord
  | .t55 => Tilt55.strictWord
  | .t56 => Tilt56.strictWord
  | .t57 => Tilt57.strictWord
theorem tguard (l:TLabel) (v:Params) (h:tiltedExactDegrees l v) :
  (tiltedOutput l v).natDegree=56 ∧ ∃ V,GateHistory (tword l) V ∧ tiltedOutput l v∈V := by
  cases l with
  | t32 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt32.exact_gate_history v a b c d e f g h'⟩
  | t45 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt45.exact_gate_history v a b c d e f g h'⟩
  | t47 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt47.exact_gate_history v a b c d e f g h'⟩
  | t48 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt48.exact_gate_history v a b c d e f g h'⟩
  | t49 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt49.exact_gate_history v a b c d e f g h'⟩
  | t52 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt52.exact_gate_history v a b c d e f g h'⟩
  | t53 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt53.exact_gate_history v a b c d e f g h'⟩
  | t54 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt54.exact_gate_history v a b c d e f g h'⟩
  | t55 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt55.exact_gate_history v a b c d e f g h'⟩
  | t56 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt56.exact_gate_history v a b c d e f g h'⟩
  | t57 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt57.exact_gate_history v a b c d e f g h'⟩
theorem topen (l:TLabel) : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U⊆{x|word56 (tword l) x} := by
  obtain ⟨U,ho,hn,h⟩ := tilted_exact_history_open l
  refine ⟨U,ho,hn,?_⟩
  rintro y hy
  obtain ⟨v,hd,eq,_⟩:=h y hy
  obtain ⟨dp,V,tr,hp⟩:=tguard l v hd
  have he : make y=tiltedOutput l v := by
    rw [←eq];exact make_inv (Nat.lt_succ_of_le dp.le)
  have ne : tiltedOutput l v≠0 := by intro hh;rw [hh,natDegree_zero] at dp;omega
  exact ⟨by rw [he,←dp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne,V,tr,he.symm ▸ hp⟩
def physicalWords : Finset GateWord := {Path17.strictWord,Path18.strictWord,Path22.strictWord,Path23.strictWord,Path24.strictWord,Path25.strictWord,Path28.strictWord,Path29.strictWord,Path30.strictWord,Path31.strictWord,Path35.strictWord,Path36.strictWord,Path37.strictWord,Path38.strictWord,Path39.strictWord,Path40.strictWord,Path41.strictWord,Path42.strictWord,Path43.strictWord,Path44.strictWord,Path46.strictWord,Tilt32.strictWord,Tilt45.strictWord,Tilt47.strictWord,Tilt48.strictWord,Tilt49.strictWord,Tilt52.strictWord,Tilt53.strictWord,Tilt54.strictWord,Tilt55.strictWord,Tilt56.strictWord,Tilt57.strictWord}
/-- Literal comparison of the 21+11 concrete certificate rows and the original restored table. -/
theorem same_table : physicalWords = listed32 := by decide +kernel
theorem all_strict_open (l:GateWord) (h:l∈listed32) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U⊆{x|word56 l x} := by
  rw [←same_table] at h
  simp only [physicalWords,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hopen .h17
  · exact hopen .h18
  · exact hopen .h22
  · exact hopen .h23
  · exact hopen .h24
  · exact hopen .h25
  · exact hopen .h28
  · exact hopen .h29
  · exact hopen .h30
  · exact hopen .h31
  · exact hopen .h35
  · exact hopen .h36
  · exact hopen .h37
  · exact hopen .h38
  · exact hopen .h39
  · exact hopen .h40
  · exact hopen .h41
  · exact hopen .h42
  · exact hopen .h43
  · exact hopen .h44
  · exact hopen .h46
  · exact topen .t32
  · exact topen .t45
  · exact topen .t47
  · exact topen .t48
  · exact topen .t49
  · exact topen .t52
  · exact topen .t53
  · exact topen .t54
  · exact topen .t55
  · exact topen .t56
  · exact topen .t57
#print axioms all_strict_open
end
end MF25.ChapterSix.PhysicalWord

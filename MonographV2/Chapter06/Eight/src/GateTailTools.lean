import HighOneTwo
namespace MF25.ChapterSix.InverseNine
open StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.HistoryJets Polynomial
noncomputable section
theorem tail_rep {a b z : ℕ} {l : GateWord} {v : Params} {V : Reg}
    (s : represents V (gatePivots ((a,b,z)::l)) (freeRows ((a,b,z)::l) v))
    (hz : z ∉ gatePivots l) : represents V (gatePivots l) (freeRows l v) := by
  intro i hi
  have e : i ≠ z := by rintro rfl;exact hz hi
  have h:=s i (Finset.mem_insert_of_mem hi)
  rw [old_row l v e] at h
  exact h
theorem raw_drop (a b z : ℕ) (l:GateWord) (v:Params) (h:z≠a+b) :
    freeRows ((a,b,z)::l) v z =
      head (gatePivots l) (freeRows l v) a (v (l.length+1) 0) *
      head (gatePivots l) (freeRows l v) b (v (l.length+1) 1) - freeRows l v (a+b) := by
  rw [new_row];simp only [nextRaw, h, ↓reduceIte]
theorem diff_factors (l x q r t : Pol) :
    l*(x+q)-t - (l*(x+r)-t) = l*(q-r) := by ring
end
end MF25.ChapterSix.InverseNine

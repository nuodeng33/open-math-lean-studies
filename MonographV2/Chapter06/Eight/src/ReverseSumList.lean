import ReverseFreeEval
namespace MF25.ChapterSix.PhysicalWord
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section
theorem sum_list {D : Finset ℕ} (xs : List ℕ) (eq : xs.toFinset=D) (hn : xs.Nodup)
    (f : ℕ→Pol) : ∑ i ∈ D, f i = (xs.map f).sum := by
  subst D
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩:=List.nodup_cons.mp hn
    simp only [List.toFinset_cons, Finset.sum_insert (by simpa using hx : x∉xs.toFinset),
      ih hs,List.map_cons,List.sum_cons]
end
end MF25.ChapterSix.PhysicalWord

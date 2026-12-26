import SixRawStageFinal
import SixTauRawProjection
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem sixTau_checked_end_ids :
    sixTauMatched.map Matched.raw = sixTauEnds.map (fun i=>some (RawSymbol.node i)) := by
  have h := congrArg (fun a : Array (RawOnly sixTauOps) => a.map RawOnly.code) sixTau_project_raw
  simpa only [Array.map_map,Function.comp_def,Matched.project] using h.trans sixTauRaw_checked_end_ids

theorem sixTauGraph_actual_residual (x v : ℕ→ℝ) (hv : GraphRealizes sixTauOps x v) (i:Fin 12) :
    v sixTauEnds[i.val]! = sixTauActualResidual x i := by
  have h := congrArg (fun a : Array (Option RawSymbol)=>a[i.val]!) sixTau_checked_end_ids
  have hs : i.val<sixTauMatched.size := by
    have he:=congrArg Array.size sixTau_checked_end_ids
    simp at he
    rw [he]; exact i.isLt
  have he : i.val<sixTauEnds.size := by exact i.isLt
  have hm : i.val < (sixTauMatched.map Matched.raw).size := by
    simpa only [Array.size_map] using hs
  have hn : i.val < (sixTauEnds.map (fun j=>some (RawSymbol.node j))).size := by
    simpa only [Array.size_map] using he
  change (sixTauMatched.map Matched.raw)[i.val]! =
    (sixTauEnds.map (fun j=>some (RawSymbol.node j)))[i.val]! at h
  rw [getElem!_pos (sixTauMatched.map Matched.raw) i.val hm,
    getElem!_pos (sixTauEnds.map (fun j=>some (RawSymbol.node j))) i.val hn] at h
  simp only [Array.getElem_map] at h
  have hh : sixTauMatched[i.val]!.raw=some (RawSymbol.node sixTauEnds[i.val]!) := by
    simpa only [getElem!_pos sixTauMatched i.val hs,getElem!_pos sixTauEnds i.val he] using h
  exact (sixTauMatched[i.val]!).cert x v hv (.node sixTauEnds[i.val]!) hh


#print axioms sixTau_checked_end_ids
#print axioms sixTauGraph_actual_residual
end
end ChapterSixVolume

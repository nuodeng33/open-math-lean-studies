import GraphRealValuation
import SevenOriginalGraphData
open scoped BigOperators
namespace ChapterSixVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def graphTopoAt (g : Array GraphOp) (i : ℕ) : Bool :=
  match g[i]? with
  | none => true
  | some op => decide (op.parentsBefore i)

def graphTopoRange (g : Array GraphOp) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => graphTopoAt g (start+j))

theorem graphTopoRange_at {g : Array GraphOp} {start len : ℕ}
    (h : graphTopoRange g start len=true) (j : ℕ) (hj : j<len) :
    graphTopoAt g (start+j)=true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem graphTopoAt_sound {g : Array GraphOp} {i : ℕ}
    (h : graphTopoAt g i=true) (hi : i<g.size) : (g[i]'hi).parentsBefore i := by
  unfold graphTopoAt at h
  rw [Array.getElem?_eq_getElem hi] at h
  exact of_decide_eq_true h

theorem sevenConeTopo_from_chunks
    (h : ∀ k : Fin 36, graphTopoRange sevenConeOps (k.val*64) 64=true) :
    GraphTopological sevenConeOps := by
  have hs : sevenConeOps.size=2263 := by decide +kernel
  intro i
  have hi : i.val<2263 := by simpa only [hs] using i.isLt
  have hb : i.val/64<36 := by omega
  let k : Fin 36 := ⟨i.val/64,hb⟩
  have he : k.val*64+i.val%64=i.val := by dsimp [k]; omega
  have hq := graphTopoRange_at (h k) (i.val%64) (Nat.mod_lt _ (by decide))
  rw [he] at hq
  exact graphTopoAt_sound hq i.isLt

theorem sevenConeTopoPart00 :
    graphTopoRange sevenConeOps 0 64=true := by
  decide +kernel

#print axioms sevenConeTopo_from_chunks
#print axioms sevenConeTopoPart00
end ChapterSixVolume

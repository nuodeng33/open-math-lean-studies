import KSFullPatchResidue

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSHol KSGerm

def readA (b : Bool) (k : Fin 6) (p : D) := split k (onBase b p) 2
def readB (b : Bool) (k : Fin 6) (p : D) := split k (onBase b p) 3

def sampleKeys (b : Bool) (k : Fin 6) (p : D) : KSLocal.Chart Keys :=
  (KSLocal.Chart.transverse k).symm
    ⟨0,0,spectatorA (readA b k p),spectatorB (readB b k p)⟩

def evaluation (z : V) : Keys →+ Surface where
  toFun v := v.val z
  map_zero' := rfl
  map_add' _ _ := rfl

def values (v : KSLocal.Chart Keys) (z : V) : KSLocal.Chart Surface :=
  tuple (evaluation z ∘ vector v)

theorem sampled (b : Bool) (k : Fin 6) (p : D) (z : V) :
    split k (vector (values (sampleKeys b k p) z)) =
      ![0,0,readA b k p + quotient (z 4,z 5),readB b k p + quotient (z 6,z 7)] := by
  rw [values,vecTuple,natural]
  have h : split k (vector (sampleKeys b k p)) =
      vector (⟨0,0,spectatorA (readA b k p),spectatorB (readB b k p)⟩ : KSLocal.Chart Keys) := by
    rw [split,tupleVec,sampleKeys]
    exact congrArg vector ((KSLocal.Chart.transverse k).apply_symm_apply _)
  rw [h]
  funext i
  fin_cases i <;> rfl

theorem tangent (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k) (z : V) :
    values (sampleKeys b k p) z =
      tuple (onBase b (sectionAt b k p (spectators z))) := by
  suffices u : split k (vector (values (sampleKeys b k p) z)) =
      split k (onBase b (sectionAt b k p (spectators z))) by
    have t := congrArg (glue k) u
    rw [glueSplit,glueSplit] at t
    exact (tupleVec _).symm.trans (congrArg tuple t)
  rw [sampled,displace,localCoordinates]
  obtain ⟨a,d⟩ := (onCrossing k _).mp h
  funext i
  fin_cases i
  · change (0:Surface) = split k (onBase b p) 0+quotient ((0,0):Pair)
    rw [a,show ((0,0):Pair)=0 from rfl,map_zero,add_zero]
  · change (0:Surface) = split k (onBase b p) 1+quotient ((0,0):Pair)
    rw [d,show ((0,0):Pair)=0 from rfl,map_zero,add_zero]
  · rfl
  rfl

end
end KSPatch
import KSFullPatchRows

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSHol

def onSlice (b : Bool) (k : Fin 6) (p : D) (z : V) :=
  sectionAt b k p (KSGerm.spectators z)

def tracks (b : Bool) (k : Fin 6) (p : D) (i : Four) (z : V) := onBase b (onSlice b k p z) i

theorem tracksAnalytic (b : Bool) (k : Fin 6) (p : D) (i : Four) :
    ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,P.Space) ω (tracks b k p i) 0 := by
  have h : tracks b k p i = quotient ∘ (fun z : V =>
      transform b (centre p+reverse b k (KSGerm.spectators z)) i) := by
    funext z
    rw [tracks,onSlice,sectionAt,descends]
    rfl
  have a := (complexTransform b).comp
     ((contDiff_const (c:=centre p)).add ((reverseAnalytic b k).comp KSGerm.spectators.contDiff))
  rw [h]
  exact (analyticQuotient _).comp 0 (contDiff_pi.mp a i).contMDiff.contMDiffAt

def physical (b : Bool) (k : Fin 6) (p : D) :=
  tuple (fun i => (⟨tracks b k p i,tracksAnalytic b k p i⟩ : Keys))

theorem physicalValue (b : Bool) (k : Fin 6) (p : D) (z : V) :
    values (physical b k p) z = tuple (onBase b (onSlice b k p z)) := by
  rw [physical,values,vecTuple]
  rfl

theorem keyExt {v w : KSLocal.Chart Keys} (h : ∀ z, values v z = values w z) : v=w := by
  have e : vector v = vector w := by
    funext i
    apply Subtype.ext
    funext z
    have a := congrArg vector (h z)
    rw [values,values,vecTuple,vecTuple] at a
    exact congrFun a i
  exact (tupleVec v).symm.trans ((congrArg tuple e).trans (tupleVec w))

theorem given (b : Bool) (k : Fin 6) (p : D) (h : (tuple (onBase b p)).meets k) :
    physical b k p = sampleKeys b k p := by
  apply keyExt
  intro z
  exact (physicalValue b k p z).trans (tangent b k p h z).symm

theorem interpolated (b : Bool) (k : Fin 6) (p : D) (z : V) :
    let x := onSlice b k p z
    let term := values (physical b k p) z
    ambientRow b 0 x = vector term ∧
    ambientRow b 1 x ∘ rotated = vector term.alternate ∧
    ∀ i, (ambientRow b (single i) x 0,ambientRow b (single i) x 1) = pairAt term i := by
  dsimp only
  rw [physicalValue,vecTuple]
  exact ⟨direct _ _,alternate _ _,retained _ _⟩

end
end KSPatch
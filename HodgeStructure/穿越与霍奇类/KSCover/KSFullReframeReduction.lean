import KSFullReframeCommon

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSGerm

def atOrigin : R →+* ℂ where
  toFun x := x.val.liftOn (fun F => F 0) (fun _ _ h => h.self_of_nhds)
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    intro x y
    obtain ⟨_,_,rfl⟩ := presents x
    obtain ⟨_,_,rfl⟩ := presents y
    rfl
  map_mul' := by
    intro x y
    obtain ⟨_,_,rfl⟩ := presents x
    obtain ⟨_,_,rfl⟩ := presents y
    rfl

theorem inChart (j : Bool) (v : KSHol.Keys) :
    (KSPatch.source j KSCov.standard).θ v = KSHol.germ (KSSeed.before j) v := by
  rw [KSPatch.source,KSCov.given,←KSCov.reverse,KSCov.Change.value]
  simp only [KSCov.charts,KSCov.self,one_mul,mul_one]
  rfl

theorem comparison (j : Bool) (v : KSHol.Keys) :
    ((KSPatch.source j KSCov.standard).θ v).map atOrigin =
      (canonical (KSSeed.before j)).θ (KSPatch.evaluation 0 v) := by
  rw [inChart]
  apply Matrix.ext
  intro i k
  exact congrArg (fun X : R2 => X i k) (KSHol.pointOrigin _ _)

def specialization (j : Bool) (v : KSHol.Keys) :=
  ((KSPatch.source j KSCov.standard).θ v).map atOrigin

def localInput (j : Bool) : Reflection KSHol.Keys (Fin 2) ℂ where
  θ := specialization j
  coherence := by
    intro v
    rw [specialization,specialization,comparison,comparison,map_neg,Reflection.coherence]

theorem restricted (j : Bool) :
    localInput j = restriction (KSPatch.evaluation 0) (canonical (KSSeed.before j)) := by
  have p : (localInput j).θ =
      (restriction (KSPatch.evaluation 0) (canonical (KSSeed.before j))).θ :=
    funext (comparison j)
  exact (Reflection.mk.injEq _ _ _ _).mpr p

theorem physical (j : Bool) (k : Fin 6) (x : KSPatch.D) :
    send (KSPatch.evaluation 0) (KSPatch.physical j k x) =
       KSPatch.tuple (KSPatch.onBase j x) := by
  have p := KSPatch.physicalValue j k x 0
  rw [KSPatch.onSlice,map_zero,KSPatch.sectionCentre] at p
  exact p

end
end KSReframe
import KSFullThetaLink
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace KSSeed
open KSTorus Complex
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Column := Fin 2 → ℂ
abbrev FibreMap := Column →L[ℂ] Column

def op (T : R2) : FibreMap := T.mulVecLin.toContinuousLinearMap

theorem opEval (T : R2) (x : Column) : op T x = T *ᵥ x := rfl

theorem stepAnalytic (a : Period) : ContDiff ℂ ω (fun x => op (step a x)) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_pi.mpr
  intro i
  have q : ContDiff ℂ ω theta := thetaEntire.contDiff
  fin_cases i
  · simp [opEval,step,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact contDiff_const.add (((q.comp contDiff_fst).mul
      ((ladderAnalytic _).comp contDiff_snd)).mul contDiff_const)
  simp [opEval,step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,divide]
  exact (((phaseAnalytic _).comp contDiff_snd).div
    ((phaseAnalytic _).comp contDiff_fst) (fun _ => unit _ _)).mul contDiff_const

structure LatticeMap where
  matrix : Pair ≃L[ℂ] Pair
  indices : Period →+ Period
  preserves : ∀ a, matrix (displacement a) = displacement (indices a)
  cofinite : ∃ n : ℕ, 0 < n ∧ ∀ a : Period, ∃ b, indices b = n • a

def identityMap : LatticeMap where
  matrix := ContinuousLinearEquiv.refl _ _
  indices := AddMonoidHom.id _
  preserves := fun _ => rfl
  cofinite := ⟨1,by norm_num,fun a => ⟨1 • a,rfl⟩⟩

namespace LatticeMap
variable (L : LatticeMap)

def pull (a : Period) (x : Pair) := step (L.indices a) (L.matrix x)
def change (i j x : Surface) := op (L.pull (shift i j x) (localZ i x))

theorem pullZero (x : Pair) : L.pull 0 x = 1 := by rw [pull,map_zero,stepZero]

theorem pullPlus (a b : Period) (x : Pair) :
    L.pull (a+b) x = L.pull a (x+displacement b) * L.pull b x := by
  rw [pull,pull,pull,map_add,map_add,L.preserves,stepPlus]

theorem transitionAnalytic (i j : Surface) :
    ContMDiffOn 𝓘(ℂ,P.Space) 𝓘(ℂ,FibreMap) ω (L.change i j) (overlap i j) :=
  chartwise (fun a z => op (L.pull a z))
    (fun _ => (stepAnalytic _).comp L.matrix.contDiff) i j

theorem reflexive (i : Surface) {x : Surface} (e : x ∈ (P.chart i).source) (u : Column) :
    L.change i i x u = u := by
  rw [change,self e,L.pullZero,opEval,Matrix.one_mulVec]

theorem transitive (i j k : Surface) {x : Surface} (e : x ∈ overlap i j)
    (d : x ∈ (P.chart k).source) (u : Column) :
    L.change j k x (L.change i j x u) = L.change i k x u := by
  rw [change,change,change,←composition e d,L.pullPlus,trans e,add_sub_cancel,
    opEval,opEval,opEval,Matrix.mulVec_mulVec]

end LatticeMap
end
end KSSeed

import KSFullPatchSplit

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def transform (b : Bool) (x : W) (i : Four) := lambda (applyRows (forward b) x i)
def opposite (b : Bool) (x : W) : W :=
  (2:ℂ)⁻¹ • applyRows (backward b) (invLambda ∘ x)

theorem companion (b : Bool) (x : W) :
    applyRows (forward b) (applyRows (backward b) x) = (2:ℂ) • x ∧
    applyRows (backward b) (applyRows (forward b) x) = (2:ℂ) • x := by
  constructor
  · rw [rowsMultiply,(squareForward b).1]
    simpa using timesRows 2 x
  rw [rowsMultiply,(squareForward b).2]
  simpa using timesRows 2 x

theorem left (b : Bool) (x : W) : opposite b (transform b x) = x := by
  have d : invLambda ∘ transform b x = applyRows (forward b) x := funext fun _ => lambdaLeft _
  rw [opposite,d,(companion b x).2,inv_smul_smul₀ two_ne_zero]

theorem right (b : Bool) (x : W) : transform b (opposite b x) = x := by
  funext i
  rw [transform,opposite,map_smul,(companion b _).1,inv_smul_smul₀ two_ne_zero]
  exact lambdaRight _

theorem transformZero (b : Bool) : transform b 0 = 0 := by
  funext i
  simp [transform,lambda]

theorem oppositeZero (b : Bool) : opposite b 0 = 0 :=
  (congrArg (opposite b) (transformZero b)).symm.trans (left b _)

theorem plus (b : Bool) (x y : W) : transform b (x+y) = transform b x+transform b y := by
  funext i
  simp only [transform,map_add,Pi.add_apply,Atlas.lambdaAdd]

theorem transformChart (b : Bool) (x : W) :
    transform b (Atlas.chart (Atlas.project x) (Atlas.project x)) =
      transform b x + embed (indexLambda ∘ latticeRows (forward b) (Atlas.start x)) := by
  have v := (eq_sub_iff_add_eq.mp (Atlas.first x)).symm
  have k : Atlas.chart (Atlas.project x) (Atlas.project x) = x + embed (Atlas.start x) :=
    v.trans (add_comm _ _)
  rw [k,plus]
  congr 1
  funext i
  rw [transform,onLattice]
  exact linearLambda _

def code (b : Bool) (k : Fin 6) (x : W) := unpack (split k (transform b x))
def reverse (b : Bool) (k : Fin 6) (z : V) := opposite b (glue k (arrange z))

theorem codeBack (b : Bool) (k : Fin 6) (z : V) : code b k (reverse b k z) = z := by
  rw [code,reverse,right,splitGlue,unpackPackage]

theorem backCode (b : Bool) (k : Fin 6) (x : W) : reverse b k (code b k x) = x := by
  rw [reverse,code,packageUnpack,glueSplit,left]

theorem backZero (b : Bool) (k : Fin 6) : reverse b k 0 = 0 := by
  rw [reverse,packageZero,glueZero,oppositeZero]

theorem codeZero (b : Bool) (k : Fin 6) : code b k 0 = 0 :=
  (congrArg (code b k) (backZero b k)).symm.trans (codeBack b k _)

end
end KSPatch
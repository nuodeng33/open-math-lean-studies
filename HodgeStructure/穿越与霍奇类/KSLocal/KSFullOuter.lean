import KSFullDual

namespace KSKoszul
open Finset

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def deltaAt (R : Type*) [CommRing R] (i j : Fin 4) : Both R :=
   fun k l => if i=k ∧ j=l then 1 else 0

def unpackBoth (F : Both R →ₗ[R] M) : Both M := fun i j => F (deltaAt R i j)

theorem deltaExpansion (x : Both R) :
    ∑ i, ∑ j, x i j • deltaAt R i j = x := by
  funext k l
  simp [deltaAt,Finset.sum_apply,ite_and]

theorem unpackAction (H : Both M) : unpackBoth (action (R:=R) H) = H := by
  funext i j
  simp [unpackBoth,deltaAt,action,testRow,ite_and]

theorem actionUnpack (F : Both R →ₗ[R] M) : action (unpackBoth F) = F := by
  apply LinearMap.ext
  intro x
  suffices h : (∑ i, ∑ j, x i j • F (deltaAt R i j)) = F x from h
  have z := congrArg F (deltaExpansion x)
  simpa only [map_sum,map_smul] using z

def sourceMap (H : Both M) : Both R →ₗ[R] M := action (unwhole H)
def sourceView (F : Both R →ₗ[R] M) : Both M := whole (unpackBoth F)

theorem sourceViewMap (H : Both M) : sourceView (sourceMap (R:=R) H) = H := by
  rw [sourceView,sourceMap,unpackAction,wholeUnwhole]

theorem sourceMapView (F : Both R →ₗ[R] M) : sourceMap (sourceView F) = F := by
  rw [sourceMap,sourceView,unwholeWhole,actionUnpack]

theorem sourceD (f g : R × R) (H : Both M) (x : Both R) :
    sourceMap (product f g H) x = -sourceMap H (wholeParity (product f g x)) := by
  conv_lhs => rw [←wholeUnwhole H,←wholeD,sourceMap,unwholeWhole]
  rw [compositionD,sourceMap]

theorem sourceLast (t : M) (x : Both R) : sourceMap (bottom (bottom t)) x = x 0 0 • t := by
  rw [sourceMap,←pureOutLast,unwholeWhole,pureOutAct]

def targetMap (H : Both (M →ₗ[R] R)) : M →ₗ[R] Both R where
  toFun x i j := H i j x
  map_add' := by intros; funext i j; simp
  map_smul' := by intros; funext i j; simp

def targetView (F : M →ₗ[R] Both R) : Both (M →ₗ[R] R) :=
   fun i j => (LinearMap.proj j).comp ((LinearMap.proj i).comp F)

theorem targetViewMap (H : Both (M →ₗ[R] R)) : targetView (targetMap H) = H := by
  funext i j
  exact LinearMap.ext (fun _ => rfl)

theorem targetMapView (F : M →ₗ[R] Both R) : targetMap (targetView F) = F :=
   LinearMap.ext (fun _ => rfl)

theorem targetD (f g : R × R) (H : Both (M →ₗ[R] R)) (x : M) :
    targetMap (product f g H) x = product f g (targetMap H x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [targetMap,row₀,row₁,row₂,row₃,D]

theorem targetLast (t : M →ₗ[R] R) (x : M) :
    targetMap (bottom (bottom t)) x = bottom (bottom (t x)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [targetMap,bottom]

end KSKoszul

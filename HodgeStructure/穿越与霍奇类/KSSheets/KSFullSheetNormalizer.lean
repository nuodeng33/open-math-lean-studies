import KSFullSheetPull

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {U : KSDeck.System A} (T : Lift U)

open KSSingle (transfer index feed matchesFrame action system)
open KSArrow (slotAt)
variable [FiniteDimensional ℂ A]
variable (s t : Fin 6) (b c : Bool)

/-- The whole normal label is first sent into the fixed chart of the
individual arrow. Its tangential part acts on the input cochain. -/
def normalize : Sec A →+ KSUnary.Coef A where
  toFun x m := feed s t ((action c T).move (transfer s t (m,0)) x) m
  map_zero' := by funext m; rw [map_zero,map_zero]
  map_add' _ _ := by funext m; rw [map_add,map_add]; rfl

theorem roll (a : Δ) (m : Γ) :
    transfer s t (m,0) + transfer s t a =
      index s t a + transfer s t (m+a.1,0) := by
  rw [KSSingle.indexValue,←map_add,←map_add]
  exact congrArg _ (Prod.ext (zero_add _).symm ((zero_add _).trans (add_zero _).symm))

variable {W : KSDeck.System A}

def pull (h : slotAt s b=slotAt t c) (r : matchesFrame T s t W) :
    KSSingle.Pull (system c T) (KSUnary.pair W.data b) where
  label := transfer s t
  term := normalize T s t c
  agrees := by
    intro a x
    funext m
    change feed s t ((action c T).move (transfer s t (m,0))
        ((action c T).move (transfer s t a) x)) m =
       W.data.move a.2 (feed s t ((action c T).move (transfer s t (m+a.1,0)) x) (m+a.1))
    rw [KSUnary.Action.together,roll,←KSUnary.Action.together,KSSingle.aligns s t b c h r]
    rfl
  l := by
    intro x
    funext m
    change feed s t ((system c T).move (transfer s t (m,0)) ((system c T).l x)) m = _
    rw [(system c T).left]
    exact congrFun ((KSSingle.pull s t b c h r).l _) m
  r := by
    intro x
    funext m
    change feed s t ((system c T).move (transfer s t (m,0)) ((system c T).r x)) m = _
    rw [(system c T).right]
    exact congrFun ((KSSingle.pull s t b c h r).r _) m

end
end KSSheet
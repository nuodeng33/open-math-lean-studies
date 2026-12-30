import KSFullProbeBoth

namespace KSLeading
open KSKoszul KSUnary KSShift
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSPlane (reset Lift)
open KSBlock (index residual)
open KSUniform (labels)
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

open KSSingle (Lifted mark transfer move)
variable [FiniteDimensional ℂ X] {U : KSDeck.System X}
    (T : Lift U) (b : Bool) {f : V → X} (x : Lifted b T f)
    (k : Fin 6) (z : V) (j : Period)

def sample : Word → Box X :=
  KSPush.single T (index b j) (reset (index b j) z) k k b b x

theorem slot (i : Fin 4) (w : Word) :
    sample T b x k z j w i = (KSSheet.lift T b j (x.val.letter i w)).val z := by
  unfold sample KSPush.single
  rw [KSPlane.sectorReset,KSSingle.self,KSRecode.same,
    show mark b (index b j,0)=j from KSBlock.back b j]
  rfl

theorem top (h : j ∈ labels z b) :
    sample T b x k z j 0 3 =
      T.U (KSSheet.axis b j) (KSSheet.clear b j z) (f (KSSheet.clear b j z)) := by
  rw [slot]
  have e : x.val.letter 3 0=x.val.a :=
    (KSSingle.system b T).toAction.identity _
  rw [e]
  exact KSStalk.topOneAt T b x z j h

theorem depends (i : Fin 4) : order (horizontal i) (fun w => sample T b x k z j w i) := by
  intro c d e
  change sample T b x k z j c i=sample T b x k z j d i
  rw [slot,slot,x.val.focus i c d e]

end
end KSLeading
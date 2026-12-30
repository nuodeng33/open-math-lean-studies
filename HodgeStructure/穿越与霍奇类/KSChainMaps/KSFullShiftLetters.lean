import KSFullShiftTables

namespace KSShift
open KSUnary KSBar KSModel KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDg (neg)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

open KSDeck (Γ V Sec)
open KSPlane (Δ Lift)
open KSSingle (coords)
variable [FiniteDimensional ℂ X]

def atPoint (m : Γ) (z : V) : Coef X →+ X where
  toFun u := (u m).val z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem normalized {U : KSDeck.Data X} {b : Bool}
    (x : Arrow (pair U b)) (m : Γ) (z : V) :
    source (coords b z) (KSDg.stream x m z) := by
  refine ⟨fun i s t q => congrArg (atPoint m z) (x.focus _ s t q),?_⟩
  intro w
  rw [KSDg.stream,KSCell.coherence]
  apply congrArg parity
  funext i
  exact mapDelta (atPoint m z) _ (x.letter i) w

def scalar (z : V) : Sec X →+ X where
  toFun u := u.val z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem original {U : KSDeck.System X} (T : Lift U) (b : Bool)
    (x : Arrow (KSSingle.system b T)) (m : KSSeed.Period) (z : V) :
    source (coords b z-KSSeed.displacement m) (fun w => KSSheet.column T b x w m z) := by
  refine ⟨fun i s t q => congrArg ((scalar z).comp (KSSheet.lift T b m)) (x.focus _ s t q),?_⟩
  intro w
  rw [KSSheet.valid]
  apply congrArg parity
  funext i
  exact mapDelta (scalar z) _ (fun s => KSSheet.raw T b x i s m) w

omit [FiniteDimensional ℂ X] in
theorem reindex (Q : Δ → Δ) (f : ℂ × ℂ) (x : Word → Box X) (h : source f x) :
    source f (fun w => x (Q ∘ w)) := by
  constructor
  · intro i s t e
    exact h.1 i _ _ (fun j u => congrArg Q (e j u))
  intro w
  rw [h.2]
  apply congrArg parity
  funext i
  unfold delta
  apply Finset.sum_congr rfl
  intro j _
  have e : omitAt j (Q ∘ w) = Q ∘ omitAt j w := rfl
  rw [e]

theorem physical {U : KSDeck.System X} (T : Lift U) (s t : Fin 6) (b c : Bool)
    (k : KSArrow.slotAt s b=KSArrow.slotAt t c) {F : V → X}
    (x : KSSingle.Lifted c T F) (m : Γ) (z : V) :
    source (coords b z) (KSPush.single T m z s t b c x) := by
  have h := original T c x.val (KSSingle.mark b (m,0)) (KSSingle.move s t (KSPlane.sector m z))
  rw [KSPlane.sector,KSSheet.shifted _ _ _ _ k] at h
  exact reindex (KSSingle.transfer s t) _ _ h

end
end KSShift
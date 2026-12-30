import KSFullJoinComposition

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSSingle (coords)
open KSShift (plain two)
open KSImplement (incoming outgoing)
variable {X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

variable {T : KSDeck.System X} {P : KSDeck.System Y}

theorem change (G : KSTurn.Map T P) (f : ℂ × ℂ) (x : Word → Box X)
    (q : KSShift.source f x) : KSShift.source f (KSPush.convert G x) := by
  refine ⟨fun i s t h => congrArg G.lin (q.1 i s t h),fun s => ?_⟩
  have e (j : Fin 4) : delta (horizontal j) (fun w => KSPush.convert G x w j) s =
      G.lin (delta (horizontal j) (fun w => x w j) s) :=
    (KSShift.mapDelta G.lin.toAddMonoidHom _ _ _).symm
  have a : KSPush.convert G x s = act G.lin (x s) := rfl
  rw [a,commuteD,q.2]
  funext i
  fin_cases i <;> simp [act,parity,e]

end
end KSJoin
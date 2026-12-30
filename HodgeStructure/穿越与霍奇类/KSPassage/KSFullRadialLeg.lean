import KSFullRadialMiddle

namespace KSRadial
open KSKoszul KSOperator KSSlot KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

open KSLevel (Hom Weight)
open KSDeck (V Γ)
open KSPlane (Lift grid)
open KSSingle (coords)
open KSSplice (leg firstMap lastMap)
variable (z : V) (b : Bool)

open KSUnary (Word)
variable {S : KSBar.Complex M} {T : KSBar.Complex N} {X : Weight M} {Y : Weight N}
   {K : KSModel.Tensor S T (KSShift.one P f)}

theorem singleAction (h : Compatible X S)
    (c : balanced X Y (single P) K) {u : Word → Box P} (a : KSRecode.focused u) :
    Hom (group X) (group Y) 1 (leg K u) :=
  acts h c (u:=KSShift.columns u) ⟨KSRecode.complete u a,KSSlot.unary u⟩ 3

theorem head {u : Word → Box M} (h : KSRecode.focused u) :
    Hom (group (paired ℂ)) (group (single M)) 1 (leg (KSSplice.drop z b) u) :=
  singleAction _ (KSSlot.double _ _) (dropping z b) h

theorem tail {u : Word → Box (M →ₗ[ℂ] ℂ)} (h : KSRecode.focused u) :
    Hom (group (single M)) (group (paired ℂ)) 1 (leg (KSSplice.join z b) u) :=
  singleAction _ (KSSlot.simple _) (adjoining z b) h

theorem out {u : Word → Box (M →ₗ[ℂ] N)} (h : KSRecode.focused u) :
    Hom (group (single M)) (group (base N)) 1 (leg (KSImplement.outgoing f) u) :=
  singleAction _ (KSSlot.simple _) (outgoing _) h

theorem into {u : Word → Box (M →ₗ[ℂ] N)} (h : KSRecode.focused u) :
    Hom (group (base M)) (group (single N)) 1 (leg (KSImplement.incoming f) u) :=
  singleAction _ (baseCompatible _) (incoming _) h

end
end KSRadial
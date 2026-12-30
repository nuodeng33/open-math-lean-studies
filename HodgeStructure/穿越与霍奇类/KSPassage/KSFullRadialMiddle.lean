import KSFullRadialSource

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

theorem crossing :
    balanced (single M) (single N) (paired (M →ₗ[ℂ] N)) (KSSplice.cross z b) := by
  intro i x h
  rw [KSSplice.crossValue]
  cases b
  · exact passes h
  exact passes (KSSlot.swap h)

theorem initial :
    balanced (paired ℂ) (base M) (paired M) (firstMap z M) :=
  fun _ _ h => starts h

theorem terminal :
    balanced (base M) (paired ℂ) (paired (M →ₗ[ℂ] ℂ)) (lastMap z M) :=
  fun _ _ h => ends h

theorem outgoing :
    balanced (single M) (base N) (single (M →ₗ[ℂ] N)) (KSImplement.outgoing f) :=
  fun _ _ h => leaves h

theorem incoming :
    balanced (base M) (single N) (single (M →ₗ[ℂ] N)) (KSImplement.incoming f) :=
  fun _ _ h => enters h

theorem dropping :
    balanced (paired ℂ) (single M) (single M) (KSSplice.drop z b) := by
  intro i x h
  rw [KSSplice.dropValue]
  cases b
  · exact removes h
  exact remains h

theorem adjoining :
    balanced (single M) (paired ℂ) (single (M →ₗ[ℂ] ℂ)) (KSSplice.join z b) := by
  intro i x h
  rw [KSSplice.joinValue]
  cases b
  · exact returns h
  exact adds h

end
end KSRadial
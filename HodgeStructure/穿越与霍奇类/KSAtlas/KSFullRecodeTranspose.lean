import KSFullRecodeEntries

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul (Box)
open KSShift (source columns)
open KSBlock (label index residual)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (transfer move mark)
open KSPlane (reset Lift)
variable {M N A B : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

open KSLane (out into total product outAt totalAt intoAt productAt)
open KSBlock (emits receives)
open KSArrow (slotAt)
variable (s t : Fin 6) (b c : Bool) (z : V)
  (u v : Γ → Word → Box (A →ₗ[ℂ] B))

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  {U : KSDeck.System (A →ₗ[ℂ] B)} (T : Lift U) {F : V → (A →ₗ[ℂ] B)}
  (x : KSSingle.Lifted c T F)

theorem compatible :
    sides s t b c (displayed T s t b c x z) (displayed T t t c c x (move s t z)) := by
  intro j
  refine ⟨agree T s t b c x z j,?_⟩
  rw [fixed]
  exact baseOrder T c x _ _

open Module

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] in
theorem duals (g : sides s t b c u v) :
    sides s t b c (fun m w i => Dual.transpose (u m w i))
      (fun m w i => Dual.transpose (v m w i)) := by
  intro j
  refine ⟨?_,post _ _ (g j).2⟩
  simp only [(g j).1]

end
end KSRecode
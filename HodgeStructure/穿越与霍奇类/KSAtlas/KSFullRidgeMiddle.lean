import KSFullRidgeClose

namespace KSRidge
open KSLane KSBlock KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Lift grid reset)
open KSSingle (move)
open KSSeed (Period)
open KSRecode (switch summed expanded)
open KSSplice (firstMap lastMap cross)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] (L : Diagram X Y Z)
  (k : Fin 6) (b i j : Bool)
  {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U) (a d : (grid (X →ₗ[ℂ] Z)).Total)

def pairHom (z : V) (H : (grid (X →ₗ[ℂ] Z)).Total) :=
  matrix (fun l n =>
    (cross (reset (joint b l n) z) b).realizes 4 (data z T H (joint b l n)))

def betweenCharts (H : (Period →₀ singleBar X) →+ (Period → singleBar Z)) :=
  across (summed s k Period) (expanded k t Period) H

def joins :=
  verified (U:=U) a d (left X i) (right s t Z j) (here s k)
    (L.path i j false) (L.path i j true)
    (fun z l => betweenCharts s t k (pairHom b T (move s k z) l))

omit [Module ℂ Y] in
theorem middle (e : KSArrow.slotAt k b = KSArrow.slotAt s i)
    (f : KSArrow.slotAt k (!b) = KSArrow.slotAt t j)
    (h : KSAssembly.mixed b T a d k)
    (u : ∀ z, L.path i j false z = betweenCharts s t k (KSBlock.crossing (move s k z) b T a))
    (v : ∀ z, L.path i j true z = betweenCharts s t k (KSBlock.crossing (move s k z) b T d)) :
    joins s t L k b i j T a d := by
  have m : verified (U:=U) a d (left X b) (fun z => product (oneD z (!b) Z))
      (onSupport k) (fun z => KSBlock.crossing z b T a)
      (fun z => KSBlock.crossing z b T d) (pairHom b T) := h
  have g := carry m (move s k) (left X i) (right s t Z j)
    (summed s k Period) (summed k s Period) (expanded k t Period) (expanded t k Period)
    (inChart s k b i e) (outChart s t k b j f)
  exact relabel g _ _ u v

end
end KSRidge
import KSFullTurningLabels

namespace KSTurning
open Filter Topology KSOuter KSSeed
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSLocale (Axes)
open KSProjection (frame)
open KSPatch (arrange split glue D W)
variable (b : Bool) (k : Fin 6)

structure Twist where
  axis : Axes
  map : Δ →+ Δ
  deck : ∀ a z, axis.f (shift a z) = shift (map a) (axis.f z)
  factor : Δ → V → ℂ
  unit : ∀ z, factor 0 z=1
  law : ∀ a d z, factor (a+d) z = factor d (shift a z)*factor a z
  hol : ∀ a, ContDiff ℂ ω (factor a)
  nz : ∀ a z, factor a z ≠ 0

def pull (L : Atlas.Multiplier Four) : Twist where
  axis := coordinates b k
  map := period b k
  deck := KSTurning.deck b k
  factor a z := L.value (lattice k a) (frame k z)
  unit z := by rw [map_zero,L.zero]
  law a d z := by rw [add_comm a,map_add,L.product,shifted]
  hol a := (L.entire _).comp (KSProjection.hol _)
  nz _ _ := L.nonzero _ _

theorem atBase (L : Atlas.Multiplier Four) (z : V) :
    planeMap k ((pull b k L).axis.f z)=KSPatch.onBase b (planeMap k z) :=
  equivariant b k z

end
end KSTurning
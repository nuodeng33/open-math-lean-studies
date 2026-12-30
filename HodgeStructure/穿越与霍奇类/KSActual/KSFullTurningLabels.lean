import KSFullTurningCoordinate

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

open KSPlane (labels pack)

def lattice : Δ →+ KSOuter.Lattice Four where
  toFun a := glue k (labels a)
  map_zero' := by
    have e : KSPlane.labels 0 = 0 := by funext i;fin_cases i <;> rfl
    rw [e]
    have t := glueSum k (0:KSOuter.Lattice Four) 0
    rw [zero_add] at t
    exact left_eq_add.mp t
  map_add' a d := by rw [KSPlane.plus,glueSum]

theorem shifted (a : Δ) (z : V) :
    frame k (shift a z) = frame k z + embed (lattice k a) := by
  change glue k (arrange (shift a z)) = glue k (arrange z)+embed (glue k (labels a))
  rw [KSPlane.translates,glueSum]
  congr 1
  apply KSDeck.inject k
  change split k (glue k (KSDeck.holonomy ∘ labels a)) =
    split k (KSDeck.holonomy ∘ glue k (labels a))
  rw [KSPatch.splitGlue,KSPatch.natural,KSPatch.splitGlue]

theorem realIndex (a : Δ) :
    ∃! n : Δ, shift n ((coordinates b k).f 0)=(coordinates b k).f (shift a 0) := by
  rw [←KSPlane.torsor k,equivariant,equivariant,KSPlane.orbit]

def norm (a : Δ) := Classical.choose (realIndex b k a).exists

theorem deck (a : Δ) (z : V) :
    (coordinates b k).f (shift a z)=shift (norm b k a) ((coordinates b k).f z) := by
  have h := Classical.choose_spec (realIndex b k a).exists
  have u : (coordinates b k).f 0=0 := by
    have l := preserves b k 0 0
    rw [zero_add] at l
    exact left_eq_add.mp l
  change shift (norm b k a) ((coordinates b k).f 0)=_ at h
  rw [KSPlane.shift,KSPlane.shift,u,zero_add,zero_add] at h
  rw [KSPlane.shift,KSPlane.shift,preserves,h]

def period : Δ →+ Δ where
  toFun := norm b k
  map_zero' := (realIndex b k 0).unique (deck b k 0 0).symm
    (by rw [KSPlane.shiftZero,KSPlane.shiftZero])
  map_add' a d := (realIndex b k (a+d)).unique (deck b k (a+d) 0).symm
    (by rw [KSPlane.shiftPlus,KSPlane.shiftPlus,deck,deck])

end
end KSTurning
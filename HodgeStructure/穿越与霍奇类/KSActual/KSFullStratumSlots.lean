import KSFullStratumFinite

namespace KSStratum
open Filter Topology KSRegular KSPin KSLocale KSResolve
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}

def oneSlot (M : Type) [AddCommGroup M] [Module ℂ M] : Box M →ₗ[ℂ] M :=
  LinearMap.proj (3 : Fin 4)

def pairSlot : Both ℂ →ₗ[ℂ] ℂ :=
  (oneSlot ℂ).comp (oneSlot (Box ℂ))

def single (q : Axes) (b : Bool) (M : Type) [AddCommGroup M] [Module ℂ M] :
    Slice Period (Box M) M where
  here z := labels (q.f z) b
  unique z := fun _ f _ g => KSUniform.labelUnique (q.f z) b f g
  evaluate := oneSlot M

def pair (q : Axes) : Slice Γ (Both ℂ) ℂ where
  here z := both (q.f z)
  unique z := fun _ f _ g => KSUniform.atMostOne (q.f z) f g
  evaluate := pairSlot

theorem singleTop (b : Bool) (z : V) (j : Period) (x : Box M) (h : x ∈ KSSlot.single M 1) :
    KSDeflate.onePlain b M z j x=0 :=
  KSBlade.single M 2 (by decide) _ (KSSlot.dSingle (KSBlock.residual z b j) h)

theorem pairTop (z : V) (j : Γ) (x : Both ℂ) (h : x ∈ KSSlot.paired ℂ 2) :
    KSDeflate.doublePlain z j x=0 :=
  KSBlade.paired ℂ 3 (by decide) _ (KSSlot.dPair
    (KSSingle.coords false (KSPlane.reset j z)) (KSSingle.coords true (KSPlane.reset j z)) h)

end
end KSStratum
import KSFullBalancedLinear

namespace KSBalanced
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
variable {W : Type} [CommRing W] (φ : T →+* W)
    {Z : Type} [AddCommGroup Z] [Module W Z]

theorem null (f : X → Y → Z) (e : Law ρ σ φ f) :
    rels ρ σ X Y ≤ LinearMap.ker (expand φ f) := by
  refine Submodule.span_le.mpr ?_
  intro x h
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  cases h with
  | plus a b v => rw [map_sub,map_add,expanded,expanded,expanded,e.add₁,sub_self]
  | sum a b v => rw [map_sub,map_add,expanded,expanded,expanded,e.add₂,sub_self]
  | times a b v => rw [map_sub,map_smulₛₗ,expanded,expanded,e.act₁,sub_self]
  | prod a b v => rw [map_sub,map_smulₛₗ,expanded,expanded,e.act₂,sub_self]

def descend (f : X → Y → Z) (e : Law ρ σ φ f) :
    box ρ σ X Y →ₛₗ[φ] Z :=
  (rels ρ σ X Y).liftQ (expand φ f) (null ρ σ φ f e)

theorem point (f : X → Y → Z) (e : Law ρ σ φ f) (x : X) (y : Y) :
    descend ρ σ φ f e (pair ρ σ x y)=f x y :=
  expanded φ f x y

end
end KSBalanced
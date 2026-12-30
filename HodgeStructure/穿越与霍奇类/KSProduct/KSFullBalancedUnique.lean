import KSFullBalancedDescend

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

theorem unique (f g : box ρ σ X Y →ₛₗ[φ] Z)
    (h : ∀ x y, f (pair ρ σ x y)=g (pair ρ σ x y)) : f=g := by
  have d : f.comp (rels ρ σ X Y).mkQ=g.comp (rels ρ σ X Y).mkQ := by
    apply Finsupp.lhom_ext
    rintro ⟨x,y⟩ c
    have b : Finsupp.single (x,y) c = c • one T x y := by
      rw [one,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [b,LinearMap.comp_apply,LinearMap.comp_apply,map_smul,map_smulₛₗ,map_smulₛₗ]
    exact congrArg (φ c • ·) (h x y)
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (rels ρ σ X Y).mkQ_surjective z
  exact LinearMap.congr_fun d v

end
end KSBalanced
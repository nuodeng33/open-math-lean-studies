import KSFullBalancedRaw

namespace KSBalanced
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]

theorem plus (x z : X) (y : Y) :
    pair ρ σ (x+z) y = pair ρ σ x y + pair ρ σ z y := by
  simpa only [pair,map_add] using same ρ σ (.plus x z y)

theorem sum (x : X) (y w : Y) :
    pair ρ σ x (y+w) = pair ρ σ x y + pair ρ σ x w := by
  simpa only [pair,map_add] using same ρ σ (.sum x y w)

theorem times (r : R) (x : X) (y : Y) :
    pair ρ σ (r • x) y = ρ r • pair ρ σ x y := by
  simpa only [pair,map_smul] using same ρ σ (.times r x y)

theorem prod (s : S) (x : X) (y : Y) :
    pair ρ σ x (s • y) = σ s • pair ρ σ x y := by
  simpa only [pair,map_smul] using same ρ σ (.prod s x y)

end
end KSBalanced
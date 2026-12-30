import KSFullBalancedRules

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

def multiply (z : Z) : T →ₛₗ[φ] Z where
  toFun t := φ t • z
  map_add' x y := by rw [map_add,add_smul]
  map_smul' r x := by rw [smul_eq_mul,map_mul,mul_smul]

def expand (f : X → Y → Z) : raw T X Y →ₛₗ[φ] Z :=
  Finsupp.lsum W (fun a : X × Y => multiply φ (f a.1 a.2))

omit [AddCommGroup X] [AddCommGroup Y] in
theorem expanded (f : X → Y → Z) (x : X) (y : Y) :
    expand φ f (one T x y)=f x y := by
  rw [expand,one,Finsupp.lsum_single]
  change φ 1 • f x y=f x y
  rw [map_one,one_smul]

structure Law (f : X → Y → Z) : Prop where
  add₁ : ∀ x x' y, f (x+x') y=f x y+f x' y
  add₂ : ∀ x y y', f x (y+y')=f x y+f x y'
  act₁ : ∀ r x y, f (r • x) y=φ (ρ r) • f x y
  act₂ : ∀ s x y, f x (s • y)=φ (σ s) • f x y

end
end KSBalanced
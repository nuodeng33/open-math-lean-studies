import LoomRank
namespace Sections
open Module Submodule
noncomputable section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
variable {W Y H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H) (c : U →ₗ[K] Y →ₗ[K] H)

def stack : (V × U) →ₗ[K] (W × Y) →ₗ[K] H where
  toFun x := (b x.1).comp (LinearMap.fst K W Y) + (c x.2).comp (LinearMap.snd K W Y)
  map_add' x y := by apply LinearMap.ext; intro z; simp [add_add_add_comm]
  map_smul' a x := by apply LinearMap.ext; intro z; simp [smul_add]

theorem stack_value (x : V × U) (y : W × Y) :
    stack b c x y = b x.1 y.1 + c x.2 y.2 := rfl

theorem opposite {P : Submodule K (V × U)} {Q : Submodule K (W × Y)}
    (h : mute (stack b c) P Q) :
    mute b (first P) (firstOnly Q) ∧ mute c (lastOnly P) (last Q) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ y hy
    change (y,0) ∈ Q at hy
    simpa [stack_value] using h x hx (y,0) hy
  · rintro x hx _ ⟨y,hy,rfl⟩
    change (0,x) ∈ P at hx
    simpa [stack_value] using h (0,x) hx y hy

end
end Sections

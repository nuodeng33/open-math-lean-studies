import KSFinalAjQuotient

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

/-- Coefficients of a row with entries in the maximal ideal of
    the length-three truncated symmetric algebra. -/
structure Row (K V B : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] where
  first : B →ₗ[K] V
  second : B →ₗ[K] Quad K V

def stage1 (f : Row K V B) := LinearMap.ker f.first

def obstruction (f : Row K V B) :=
  f.first.prod ((shadow f.first.range).mkQ.comp f.second)

def stage2 (f : Row K V B) := LinearMap.ker (obstruction f)

theorem stage_two (f : Row K V B) (z : B) :
    z∈stage2 f ↔ f.first z=0 ∧ f.second z∈shadow f.first.range := by
  rw [stage2,LinearMap.mem_ker]
  change (f.first z,(shadow f.first.range).mkQ (f.second z))=(0,0) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr_right fun _ => Submodule.Quotient.mk_eq_zero _

theorem smaller (f : Row K V B) : stage2 f ≤ stage1 f :=
  fun z hz => ((stage_two f z).mp hz).1

/-- The product of the first and transposed second rows is zero
    exactly when their linear terms multiply to zero in all slots. -/
def compatible (f : Row K V B) (g : Row K V (Dual K B)) :=
  ∀ x y, times K (f.first x) (g.first y)=0

theorem collapse {f : Row K V B} {g : Row K V (Dual K B)} (h : compatible f g) :
    f.first=0 ∨ g.first=0 := by
  by_cases hx : ∀ x,f.first x=0
  · exact .inl (LinearMap.ext hx)
  push Not at hx
  obtain ⟨x,hx⟩ := hx
  exact .inr (LinearMap.ext fun y => (times_zero.mp (h x y)).resolve_left hx)

end ArtinJets
end
end KSFinal

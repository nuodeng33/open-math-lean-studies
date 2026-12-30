import KSFinalAjSteps

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def Pareto (F : ℕ→ℕ→Prop) (x y : ℕ) :=
  F x y ∧ ∀ u v, F u v → x≤u → y≤v → x=u ∧ y=v

/-- Two conditions that suffice for the conclusion, without requiring
    a particular choice of bases or a parametrization of the witnesses. -/
structure Classified (r : ℕ) (F : ℕ→ℕ→Prop) : Prop where
  upper : ∀ x y, F x y → ∃ j≤r,x≤j ∧ y≤total r j
  witness : ∀ j≤r,F j (total r j)

theorem classify [FiniteDimensional K V] [FiniteDimensional K B]
    (h : 2*tri (finrank K V)≤finrank K B) :
    Classified (finrank K V) (feasible K V B) :=
  ⟨fun _ _ => dominates,fun j hj => build j hj ((ceiling hj).trans h)⟩

variable {r : ℕ} {F : ℕ→ℕ→Prop}

theorem Classified.frontier (c : Classified r F) (x y : ℕ) :
    Pareto F x y ↔ x≤r ∧ x+1≠r ∧ y=total r x := by
  constructor
  · rintro ⟨h,hmax⟩
    obtain ⟨j,hj,hx,hy⟩ := c.upper x y h
    obtain ⟨rfl,rfl⟩ := hmax _ _ (c.witness j hj) hx hy
    refine ⟨hj,?_,rfl⟩
    intro he
    have ht := step (show x<r by omega)
    rw [he,tsub_self,add_zero] at ht
    have hh := (hmax _ _ (c.witness r le_rfl) hj ht.le).1
    omega
  rintro ⟨hx,hn,rfl⟩
  refine ⟨c.witness _ hx,?_⟩
  intro u v hv hxu hy
  obtain ⟨j,hj,hu,hw⟩ := c.upper u v hv
  have he : x=j := by
    by_contra hne
    have := strict (show x<j by omega) hj (by omega)
    omega
  subst j
  omega

end ArtinJets
end
end KSFinal

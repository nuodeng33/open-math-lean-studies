import KSFinalAjTrailing

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def feasible (K V B : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] (x y : ℕ) :=
  ∃ (f : Row K V B) (g : Row K V (Dual K B)),
    compatible f g ∧ firstLoss f g=x ∧ nextLoss f g=y

variable [FiniteDimensional K V] [FiniteDimensional K B]

theorem build (j : ℕ) (hj : j≤finrank K V)
    (hh : total (finrank K V) j≤finrank K B) :
    feasible K V B j (total (finrank K V) j) := by
  rw [total] at hh
  obtain ⟨f,hf,hd⟩ := leading_row (B:=B) hj (by omega)
  obtain ⟨S,hS,hs⟩ := choose_inside (U:=stage2 f)
    (show tri (finrank K V) ≤ finrank K (stage2 f) by omega)
  obtain ⟨g,hg,hr⟩ := trailing_row (V:=V) S hs
  have h : compatible f g := by intro x y;rw [hg,LinearMap.zero_apply,times_zero];exact .inr rfl
  refine ⟨f,g,h,(only_line f hg).trans hf,?_⟩
  rw [nextLoss,hr,pairing_kernel S _ hS hd,hs,total]

theorem dominates {x y : ℕ} (h : feasible K V B x y) :
    ∃ j≤finrank K V,x≤j ∧ y≤total (finrank K V) j := by
  obtain ⟨f,g,he,rfl,rfl⟩ := h
  exact loss_cap he

end ArtinJets
end
end KSFinal

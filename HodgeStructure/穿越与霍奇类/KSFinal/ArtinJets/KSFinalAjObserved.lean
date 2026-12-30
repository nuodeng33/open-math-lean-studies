import KSFinalAjSlots

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

variable [FiniteDimensional K B]

theorem split_left (f : Row K V B) (g : Row K V (Dual K B)) :
    IsGreatest {n | pairs f g false n} (finrank K B-firstLoss f g) := by
  simp only [pair_left]
  exact split_rank _ _

theorem split_right (f : Row K V B) (g : Row K V (Dual K B)) :
    IsGreatest {n | pairs f g true n} (finrank K B-nextLoss f g) := by
  simp only [pair_right]
  exact split_rank _ _

theorem measured_iff (x y : ℕ) : measured K V B x y ↔ feasible K V B x y := by
  constructor
  · rintro ⟨f,g,s,t,h,hs,ht,hl,hr⟩
    have hl' := hl.unique (split_left f g)
    have hr' := hr.unique (split_right f g)
    have h1 : firstLoss f g≤finrank K B := Nat.sub_le _ _
    have h2 : nextLoss f g≤finrank K B := Nat.sub_le _ _
    exact ⟨f,g,h,by omega,by omega⟩
  rintro ⟨f,g,h,rfl,rfl⟩
  exact ⟨f,g,_,_,h,Nat.add_sub_of_le (Nat.sub_le _ _),Nat.add_sub_of_le (Nat.sub_le _ _),
    split_left f g,split_right f g⟩

theorem physical [FiniteDimensional K V] (h : 2*tri (finrank K V)≤finrank K B) :
    Classified (finrank K V) (measured K V B) := by
  have he : measured K V B=feasible K V B :=
    funext fun x => funext fun y => propext (measured_iff x y)
  rw [he]
  exact classify h

end ArtinJets
end
end KSFinal

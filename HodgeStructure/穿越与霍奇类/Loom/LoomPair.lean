import PrismExact
namespace Sections
open Module Submodule
noncomputable section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def first (P : Submodule K (V × U)) := P.map (LinearMap.fst K V U)
def last (P : Submodule K (V × U)) := P.map (LinearMap.snd K V U)
def firstOnly (P : Submodule K (V × U)) := P.comap (LinearMap.inl K V U)
def lastOnly (P : Submodule K (V × U)) := P.comap (LinearMap.inr K V U)

theorem lost_first (P : Submodule K (V × U)) :
    P ⊓ LinearMap.ker (LinearMap.fst K V U) = (lastOnly P).map (LinearMap.inr K V U) := by
  ext x
  constructor
  · rintro ⟨hx,ha⟩
    have he : LinearMap.inr K V U x.2=x := Prod.ext (Eq.symm ha) rfl
    refine ⟨x.2,?_,he⟩
    change LinearMap.inr K V U x.2 ∈ P
    rwa [he]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨hv,rfl⟩

theorem lost_last (P : Submodule K (V × U)) :
    P ⊓ LinearMap.ker (LinearMap.snd K V U) = (firstOnly P).map (LinearMap.inl K V U) := by
  ext x
  constructor
  · rintro ⟨hx,ha⟩
    have he : LinearMap.inl K V U x.1=x := Prod.ext rfl (Eq.symm ha)
    refine ⟨x.1,?_,he⟩
    change LinearMap.inl K V U x.1 ∈ P
    rwa [he]
  · rintro ⟨v,hv,rfl⟩
    exact ⟨hv,rfl⟩

end
end Sections

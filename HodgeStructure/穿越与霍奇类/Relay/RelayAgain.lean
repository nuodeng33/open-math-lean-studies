import RelayStable

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {P : End K V} {A : Submodule K (End K V)}


theorem reversible [FiniteDimensional K V]
    (self : ∀ x y, B.b x (P y) = B.b (P x) y)
    (m : ∀ u ∈ A, P*u ∈ A) (x : V) :
    Function.Surjective (P.restrict (stable m x)) := by
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨u,_,hu⟩ := v.property
  have h : P (v : V) = 0 := congrArg (fun y : testSpace A P x => (y : V))
    (LinearMap.mem_ker.mp hv)
  exact Subtype.ext (no_kernel self ⟨atVec x u,hu⟩ h)

theorem twice [FiniteDimensional K V]
    (self : ∀ x y, B.b x (P y) = B.b (P x) y)
    (one : 1 ∈ A) (m : ∀ u ∈ A, P*u ∈ A) (x : V) :
    ∃ u ∈ A, P (P (u x)) = P x := by
  obtain ⟨v,h⟩ := reversible self m x ⟨P x, introduced one P x⟩
  obtain ⟨u,hu,e⟩ := v.property
  refine ⟨u,hu,?_⟩
  have t : P (v : V) = P x := congrArg (fun y : testSpace A P x => (y : V)) h
  rw [← e] at t
  exact t

end Relay
end

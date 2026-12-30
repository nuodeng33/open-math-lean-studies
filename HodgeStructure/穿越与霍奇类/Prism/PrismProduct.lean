import PrismQuota
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H)

def mute (T : Submodule K V) (S : Submodule K W) :=
  ∀ x ∈ T, ∀ y ∈ S, b x y = 0

def mixed (M : Submodule K (Tri V)) (N : Submodule K (Tri W)) :=
  ∀ x ∈ M, ∀ y ∈ N, b x.1 y.1 + b x.2.1 y.2.1 = 0

theorem distinct {M : Submodule K (Tri V)} {N : Submodule K (Tri W)}
    (h : mixed b M N) : mute b (pure M) (pure N) := by
  intro v hv w hw
  obtain ⟨x,hx,hx',rfl⟩ := (pure_mem M v).mp hv
  obtain ⟨y,hy,hy',rfl⟩ := (pure_mem N w).mp hw
  simpa [hx',hy'] using h _ hx _ hy

theorem stock_pair {T : Submodule K V} {S : Submodule K W}
    (h : mute b T S) (U B : Submodule K V) (R C : Submodule K W)
    (hu : U ≤ T) (hr : R ≤ S) :
    mixed b (stock U B) (stock R C) := by
  intro x hx y hy
  rw [h _ (hu hx.1) _ (hr hy.1),h _ (hu hx.2.1) _ (hr hy.2.1),add_zero]

end
end Sections

import QuadricReadTensor

noncomputable section

open TensorProduct

namespace QuadricRead

variable {k U V T A B : Type*} [Field k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    [Module k U] [Module k V] [Module k T] [Module k A] [Module k B]

variable {Y Z W H : Type*} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [AddCommGroup H] [Module k Y] [Module k Z] [Module k W] [Module k H]

/-- The top field degree in a truncated product. The full adjacent cochain
spaces allow lower columns and other outgoing components. -/
structure Corner (D : U →ₗ[k] V) (δ : A →ₗ[k] T) (ρ : B →ₗ[k] T)
    (d₀ : Y →ₗ[k] Z) (d₁ : Z →ₗ[k] W) (R : B →ₗ[k] H) where
  square : ∀ y, d₁ (d₀ y) = 0
  proj : Z →ₗ[k] V ⊗[k] T
  incl : V ⊗[k] T →ₗ[k] Z
  retract : ∀ t, proj (incl t) = t
  left : Y →ₗ[k] U ⊗[k] B
  below : Y →ₗ[k] V ⊗[k] A
  edge : ∀ y, proj (d₀ y) =
    TensorProduct.map D ρ (left y) + TensorProduct.map LinearMap.id δ (below y)
  above : U ⊗[k] B →ₗ[k] Y
  other : U ⊗[k] H →ₗ[k] Z
  incoming : ∀ u t, d₀ (above (u ⊗ₜ[k] t)) =
    incl (D u ⊗ₜ[k] ρ t) - other (u ⊗ₜ[k] R t)
  through : V ⊗[k] H →ₗ[k] W
  outgoing : ∀ x t, d₁ (incl (x ⊗ₜ[k] ρ t)) = through (x ⊗ₜ[k] R t)

variable {D : U →ₗ[k] V} {δ : A →ₗ[k] T} {ρ : B →ₗ[k] T}
    {d₀ : Y →ₗ[k] Z} {d₁ : Z →ₗ[k] W} {R : B →ₗ[k] H}
    (c : Corner D δ ρ d₀ d₁ R)

theorem top_closed {t : B} (ht : R t = 0) (x : V) :
    d₁ (c.incl (x ⊗ₜ[k] ρ t)) = 0 := by
  rw [c.outgoing,ht,tmul_zero,map_zero]

theorem top_exact {t : B} (ht : R t = 0) (u : U) :
    d₀ (c.above (u ⊗ₜ[k] t)) = c.incl (D u ⊗ₜ[k] ρ t) := by
  rw [c.incoming,ht,tmul_zero,map_zero,sub_zero]

theorem top_boundary (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0) (y : Y) :
    coeff l V (c.proj (d₀ y)) ∈ D.range := by
  rw [c.edge]
  exact coeff_value l D ρ δ h _ _

theorem top_detect (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0)
    {t : B} (ht : R t = 0) (hone : l (ρ t) = 1) (x : V) :
    c.incl (x ⊗ₜ[k] ρ t) ∈ d₀.range ↔ x ∈ D.range := by
  constructor
  · rintro ⟨y,hy⟩
    have g := top_boundary c l h y
    rwa [hy,c.retract,coeff_pure,hone,one_smul] at g
  · rintro ⟨u,rfl⟩
    exact ⟨_,top_exact c ht u⟩

end QuadricRead

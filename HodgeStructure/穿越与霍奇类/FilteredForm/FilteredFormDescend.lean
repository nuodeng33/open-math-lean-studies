import FilteredFormLevel

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)

def Reads (R : E →ₗ[𝕜] E) (S : T →ₗ[𝕜] T) : Prop :=
  ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, D.pair (R x) y = D.form (S (D.proj x)) (D.proj y)

def Strict (R : E →ₗ[𝕜] E) : Prop :=
  ∀ i, ∀ x ∈ D.level i, R x ∈ D.level (i+1)

def Opposite : Prop :=
  ∀ i, ∀ x ∈ D.level (i+1), ∀ y ∈ D.level (-i), D.pair x y = 0

theorem test_zero {R : E →ₗ[𝕜] E} {S : T →ₗ[𝕜] T}
    (ho : Opposite D) (hr : Strict D R) (hs : Reads D R S)
    {j : ℤ} {t u : T} (ht : t ∈ graded D j) (hu : u ∈ graded D (-j)) :
    D.form (S t) u = 0 := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := lift_pair D ht hu
  rw [← hs x hx.1 y hy.1]
  exact ho j _ (hr _ _ hx.2) _ hy.2

end FilteredForm

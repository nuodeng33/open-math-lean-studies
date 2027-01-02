import RgSkew
import RgSp

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable [FiniteDimensional K V] [CharZero K]

theorem orthogonal (symB : ∀ u z, B u z = B z u)
    (inj : Function.Injective B) (S : Set V) (norm : ∀ v ∈ S, B v v = 1)
    (conn : Connected B S) (span : Submodule.span K S = ⊤)
    (J : Submodule K (Module.End K V))
    (sk : ∀ X ∈ J, Preserves B X)
    (stay : ∀ v ∈ S, ∀ X ∈ J, mirror B v * X * mirror B v ∈ J)
    (pos : ∃ X ∈ J, X ≠ 0)
    (A : Module.End K V) (h : Preserves B A) :
    A ∈ J := by
  obtain ⟨X,m,e⟩ := pos
  have full := spread B J symB S norm conn span sk stay
  have flip (x y : V) : B x y = (1:K) * B y x := by rw [one_mul]; exact symB x y
  refine complete B inj J 1 flip (one_mul 1) ?_ A h
  intro x y
  rw [one_smul]
  exact all_skew B J symB inj full X (sk X m) m e y x

end RootGroups

import JetLayer
import Mathlib.Algebra.Group.Monoid

/-! Vanishing of successive symbols under all parameter derivatives.
    U k can be taken to be the tensor product of the motion space
    and the lower test space. -/
namespace JetSymbol

structure Data (p m : ℕ) (M : Type) [AddCommGroup M] where
  U : ℕ → Type
  V : ℕ → Type
  motion : ∀ k, U k → V k
  onto : ∀ k, p ≤ k → k ≤ m*(p-1) → Function.Surjective (motion k)
  coeff : ∀ k, V k → M
  rest : ∀ k, U k → M
  earlier : ∀ k, p ≤ k → k ≤ m*(p-1) →
    (∀ i, p ≤ i → i < k → ∀ v, coeff i v = 0) → ∀ u, rest k u = 0

namespace Data

variable {p m : ℕ} {M : Type} [AddCommGroup M] [IsAddTorsionFree M] (D : Data p m M)

def closed : Prop := ∀ k, p ≤ k → k ≤ m*(p-1) → ∀ u,
    k • D.coeff k (D.motion k u) + D.rest k u = 0

def upper : Prop := ∀ k, p ≤ k → k ≤ m*(p-1) → ∀ v, D.coeff k v = 0

theorem eliminate (hp : 0 < p) (h : D.closed) : D.upper := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hlo hhi v
    obtain ⟨u,rfl⟩ := D.onto k hlo hhi v
    have hr := D.earlier k hlo hhi (fun i hi hik => ih i hik hi (by omega)) u
    have he := h k hlo hhi u
    rw [hr, add_zero] at he
    apply eq_of_nsmul_eq_nsmul_of_addCommute (n:=k) (by omega) (by exact add_comm (D.coeff k (D.motion k u)) (0:M))
    rwa [nsmul_zero]

omit [IsAddTorsionFree M] in
theorem converse (h : D.upper) : D.closed := by
  intro k hlo hhi u
  have hr := D.earlier k hlo hhi (fun i hi hik => h i hi (by omega)) u
  rw [hr, h k hlo hhi,nsmul_zero,add_zero]

theorem criterion (hp : 0 < p) : D.closed ↔ D.upper :=
  ⟨D.eliminate hp,D.converse⟩

end Data
end JetSymbol

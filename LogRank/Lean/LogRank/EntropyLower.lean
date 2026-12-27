module

public import LogRank.EntropyTerms

/-! A single entropy witness acts on every finite positive expansion
at the same priors. The lower bound has no additive constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

variable {Z : X → Y → ℝ} {c : ℝ}

theorem Restrained.test (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (hz : Pays p q Z c) :
    (H:ℝ)*expectation (Z * residual (bad f b) p q) p q ≤ interaction (bad f b) p q*c := by
  induction hz with
  | offset A B =>
    have he : (fun i j => A i + B j) =
        (fun i (_ : Y) => A i) + (fun (_ : X) j => B j) := rfl
    rw [he,add_mul,expect_add,offset_left _ p hq,offset_right _ hp q]
    simp
  | @term u v a hu hv ha =>
    rw [smul_mul_assoc,expect_mul,atom_value h k,residual_expect _ _ _ hu hv,
      mul_left_comm (H:ℝ),mul_left_comm (interaction _ _ _) a]
    exact mul_le_mul_of_nonneg_left (e u v hu hv) ha
  | add _ _ h₁ h₂ =>
    rw [add_mul,expect_add,mul_add,mul_add]
    exact add_le_add h₁ h₂
  | mono _ he ht => exact ht.trans (mul_le_mul_of_nonneg_left he hi.le)

theorem Restrained.lower (e : Restrained f b p q H) (hp : Law p) (hq : Law q)
    (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (hz : Pays p q (yes f b) c) :
    (H:ℝ) ≤ c := by
  have ht := e.test hp hq h k hi hz
  rw [interaction_eq hp hq,mul_comm (H:ℝ)] at ht
  exact le_of_mul_le_mul_left ht hi

end LogRank.Signal

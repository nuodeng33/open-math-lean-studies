module

public import TensorFrontiers.TR19.Extension.Many
public import TensorFrontiers.TR19.Hurwitz

/-!
# TR-19. Higher-order extensions and sharp families

Given a real normed multiplication of type `[a,k,k]`, inserting a new
mode of size `a` in a format with a mode of size `k` divides the optimal
ratio by `√a`. The other dimensions are arbitrary and may be permuted.

For an odd-size sharp triple `[k,p,p]`, prepend any list of positive
dimensions bounded by `rho k`. All these extensions can use the same
mode `k`. The squared reciprocal ratio is multiplied by the product of
the new dimensions. In particular, any number of binary modes is allowed
when `k` is even.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Extension

variable {d : ℕ}

/-- Arbitrarily many binary directions may act on any fixed even mode. -/
theorem tau_binary_extensions (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) (i : Fin d)
    (hi : Even (n i)) (b : ℕ) :
    tau (prependMany (List.replicate b 2) n) = tau n / Real.sqrt (2 ^ b) := by
  have hom : OrthMul 2 (n i) :=
    orthMul_of_hrAdmissible 2 _ (show 2 ∣ n i from even_iff_two_dvd.mp hi)
  have hL : Allowed n (List.replicate b 2) := by
    apply Allowed.of_targets
    intro a ha
    have he := (List.mem_replicate.mp ha).2
    subst a
    exact ⟨by decide, i, hom⟩
  rw [tau_prepend_many n hn _ hL, List.prod_replicate]
  push_cast
  rfl

/-- Exact formula from a neighboring multiplication and any list of actions
on the distinguished leading mode. -/
theorem tau_odd_prefix_of_orthMul (L : List ℕ) (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : OrthMul k (p - 1) ∨ OrthMul k (p + 1))
    (hL : ∀ a ∈ L, 0 < a ∧ OrthMul a k) :
    tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) := by
  have hl : Allowed ![k,p,p] L := by
    apply Allowed.of_targets
    intro a ha
    exact ⟨(hL a ha).1, 0, (hL a ha).2⟩
  rw [tau_prepend_many _ (Square.dims_pos hk hp.pos) L hl,
    tau_odd_of_neighbor k p hk hp h, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- Divisibility version of the higher-order odd-square formula. -/
theorem tau_odd_prefix_of_hrAdmissible (L : List ℕ) (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : HRAdmissible k (p - 1) ∨ HRAdmissible k (p + 1))
    (hL : ∀ a ∈ L, 0 < a ∧ HRAdmissible a k) :
    tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) :=
  tau_odd_prefix_of_orthMul L k p hk hp
    (h.imp (orthMul_of_hrAdmissible _ _) (orthMul_of_hrAdmissible _ _))
    (fun a ha => ⟨(hL a ha).1, orthMul_of_hrAdmissible a k (hL a ha).2⟩)

/-- A positive list of dimensions at most `rho k` can precede a sharp odd triple. -/
theorem tau_odd_prefix (L : List ℕ) (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : k ≤ max (rho (p - 1)) (rho (p + 1))) (hL : ∀ a ∈ L, 0 < a ∧ a ≤ rho k) :
    tau (prependMany L ![k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (k * (p - 1 : ℝ) + 1)) := by
  have hl : ∀ a ∈ L, 0 < a ∧ ∃ i, a ≤ rho (![k,p,p] i) :=
    fun a ha => ⟨(hL a ha).1, 0, (hL a ha).2⟩
  rw [tau_prefix_of_le_rho _ (Square.dims_pos hk hp.pos) L hl,
    tau_odd_of_le_max_rho k p hk hp h, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

/-- The binary-prefix specialization requires only that the leading size be even. -/
theorem tau_odd_binary_prefix (b k p : ℕ) (hk : 0 < k) (he : Even k) (hp : Odd p)
    (h : k ≤ max (rho (p - 1)) (rho (p + 1))) :
    tau (prependMany (List.replicate b 2) ![k,p,p]) =
      1 / Real.sqrt (2 ^ b * (k * (p - 1 : ℝ) + 1)) := by
  rw [tau_binary_extensions _ (Square.dims_pos hk hp.pos) 0 he b,
    tau_odd_of_le_max_rho k p hk hp h,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ b)]
  ring

end TensorFrontiers.TR19

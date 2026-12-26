module

public import TensorFrontiers.TR19.Quaternion.Bridge
public import TensorFrontiers.TR19.Quaternion.Identity
public import TensorFrontiers.TR19.Quaternion.Octonion

/-!
# TR-19. Odd square slices and quaternionic extremizers

For real `k × p × p` tensors with `p` odd, rotating the slices gives a squared
reciprocal ratio at most `k(p - 1) + 1`. Quaternionic multiplication and its
three-dimensional compression attain this for every `1 ≤ k ≤ 4`. Octonions
extend the formula to `1 ≤ k ≤ 8` for `p` congruent to 1 or 7 modulo 8.

The `3 × 3 × 3` value is known from Agrachev, Kozhasov and Uschmajew,
*Chebyshev polynomials and best rank-one approximation ratio*,
https://arxiv.org/abs/1904.00488.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

/-- Any family with the extremal slice norms gives equality in the odd bound. -/
theorem tau_of_profile (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : Square.Profile k p ((p : ℝ) - 1) 1) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) := by
  obtain ⟨A,hA,hw⟩ := h.realize hk
  exact le_antisymm (Square.tau_upper hk hp.pos (Square.limit_pos k hp.pos) hA hw)
    (tau_odd_lower k p hk hp)

/-- Sharp odd-size bound with up to four slices. -/
theorem tau_odd_le_four (k p : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) (hp : Odd p) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) :=
  tau_of_profile k p hk hp ((Square.profile_odd p hp).restrict hk4)

theorem tau_three_odd (p : ℕ) (hp : Odd p) :
    tau ![3,p,p] = 1 / Real.sqrt (3 * p - 2 : ℝ) := by
  rw [tau_odd_le_four 3 p (by decide) (by decide) hp]
  push_cast
  ring_nf

theorem tau_four_odd (p : ℕ) (hp : Odd p) :
    tau ![4,p,p] = 1 / Real.sqrt (4 * p - 3 : ℝ) := by
  rw [tau_odd_le_four 4 p (by decide) (by decide) hp]
  push_cast
  ring_nf

/-- The octonionic construction handles up to eight directions when `p ≡ ±1 mod 8`. -/
theorem tau_odd_le_eight (k p : ℕ) (hk : 0 < k) (hk8 : k ≤ 8) (hp : p % 8 = 1 ∨ p % 8 = 7) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) := by
  have hodd : Odd p := by rw [Nat.odd_iff]; omega
  exact tau_of_profile k p hk hodd ((Square.profile_octonionic p hp).restrict hk8)

end TensorFrontiers.TR19

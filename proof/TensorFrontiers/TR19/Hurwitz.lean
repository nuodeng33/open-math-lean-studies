module

public import TensorFrontiers.TR19.Hurwitz.Existence
public import TensorFrontiers.TR19.Hurwitz.Compression
public import TensorFrontiers.TR19.Quaternion

/-!
# Hurwitz–Radon constructions for the tensor ratio

The divisibility test supplies orthogonal multiplications of every
admissible square size. In odd size, an admissible multiplication in
either neighboring dimension suffices to attain the improved bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz

/-- An orthogonal multiplication attains the basic dimension bound. -/
theorem tau_of_orthMul (k p : ℕ) (hk : 0 < k) (hp : 0 < p) (h : OrthMul k p) :
    tau ![k,p,p] = 1 / Real.sqrt (k * p : ℝ) := by
  have hkp : 0 < (k * p : ℝ) := by positivity
  apply le_antisymm
  · obtain ⟨A,hA⟩ := h
    obtain ⟨B,hB,hw⟩ := (full_profile hA).realize hk
    exact tau_upper hk hp hkp hB (by simpa using hw)
  · have hn := Square.dims_pos hk hp
    obtain ⟨T,hT,hmin⟩ := tau_attained _ hn
    obtain ⟨A,rfl⟩ := exists_family T
    rw [frobSq_tensor] at hT
    have hb := controls_spectral hk hp A
    rw [hmin] at hb
    have hslice (i : Fin k) : matSq (A i) ≤ (p : ℝ) * tau ![k,p,p] ^ 2 := by
      have hi := hb _ (sq_single i)
      rw [combine_basis] at hi
      exact matSq_le hi
    have hle : 1 ≤ (k * p : ℝ) * tau ![k,p,p] ^ 2 := by
      calc
        1 = weight A := hT.symm
        _ ≤ ∑ _ : Fin k, (p : ℝ) * tau ![k,p,p] ^ 2 :=
          Finset.sum_le_sum fun i _ => hslice i
        _ = _ := by simp [mul_assoc]
    have hr := Real.sqrt_pos.mpr hkp
    apply (div_le_iff₀ hr).mpr
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (tau_pos _ hn).le hr.le)).mp
    rwa [one_pow, mul_pow, Real.sq_sqrt hkp.le, mul_comm]

theorem tau_of_le_rho (k p : ℕ) (hk : 0 < k) (hp : 0 < p) (h : k ≤ rho p) :
    tau ![k,p,p] = 1 / Real.sqrt (k * p : ℝ) :=
  tau_of_orthMul k p hk hp (orthMul_of_le_rho k p hp h)

/-- An orthogonal multiplication of either adjacent size suffices for equality. -/
theorem tau_odd_of_neighbor (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : OrthMul k (p - 1) ∨ OrthMul k (p + 1)) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) := by
  apply tau_of_profile k p hk hp
  exact h.elim (profile_of_orthMul_pred hk hp.pos) (profile_of_orthMul_succ hk)

theorem tau_odd_of_hrAdmissible (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : HRAdmissible k (p - 1) ∨ HRAdmissible k (p + 1)) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) :=
  tau_odd_of_neighbor k p hk hp
    (h.imp (orthMul_of_hrAdmissible _ _) (orthMul_of_hrAdmissible _ _))

/-- The odd-order formula throughout the neighboring Hurwitz–Radon range. -/
theorem tau_odd_of_le_max_rho (k p : ℕ) (hk : 0 < k) (hp : Odd p)
    (h : k ≤ max (rho (p - 1)) (rho (p + 1))) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) := by
  apply tau_odd_of_hrAdmissible k p hk hp
  rcases le_max_iff.mp h with h|h
  · left
    by_cases hzero : p - 1 = 0
    · rw [HRAdmissible, hzero]
      exact dvd_zero _
    exact (hrAdmissible_iff _ _ (Nat.pos_of_ne_zero hzero)).mpr h
  · exact Or.inr ((hrAdmissible_iff _ _ (Nat.succ_pos p)).mpr h)

end TensorFrontiers.TR19

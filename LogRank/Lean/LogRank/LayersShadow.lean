module

public import LogRank.LayersShadowEdges
import Mathlib.Tactic.Linarith

/-! A weighted closed-neighborhood inequality for a Hamming ball. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Shadow

open Finset Halo

variable {r d : ℕ}

private theorem edge_ratio (u z : (Fin r → ZMod 2) → ℝ) (hz : ∀ x, 0 ≤ z x)
    (h : ∀ x (j : Fin r), x j = 0 → u x ≤ z (x + Pi.single j 1)) (d : ℕ) :
    band u d * (r.choose (d+1) : ℝ) ≤ band z (d+1) * (r.choose d : ℝ) := by
  by_cases hd : d ≤ r
  · have he : (r.choose (d+1) : ℝ) * ((d : ℝ)+1) = r.choose d * ((r : ℝ) - d) := by
      rw [← Nat.cast_sub hd]
      exact_mod_cast Nat.choose_succ_right_eq r d
    apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ)+1 by positivity)
    rw [mul_assoc, he]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_right (up_edges u z hz h d)
        (show 0 ≤ (r.choose d : ℝ) by positivity)
  simp [Nat.choose_eq_zero_of_lt (show r < d by omega),
    Nat.choose_eq_zero_of_lt (show r < d+1 by omega)]

private theorem advance {b c v w : ℝ}
    (hw : v = w + b) (hb : 0 < b) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hr : c*w ≤ b*v)
    {U u Z z : ℝ} (h₁ : U*v ≤ Z*w) (h₂ : U+u ≤ Z) (h₃ : u*c ≤ z*b) :
    (U+u)*(v+c) ≤ (Z+z)*v := by
  apply le_of_mul_le_mul_right _ hb
  have h4 := mul_le_mul_of_nonneg_right h₁ hc
  have h5 := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hr)
  have h6 := mul_le_mul_of_nonneg_right h₃ hv
  rw [show w = v-b by linarith] at h4 h5
  linarith only [h4,h5,h6]

theorem total_bound (u z : (Fin r → ZMod 2) → ℝ) (hz : ∀ x, 0 ≤ z x)
    (h0 : ∀ x, u x ≤ z x)
    (h1 : ∀ x (j : Fin r), x j = 0 → u x ≤ z (x + Pi.single j 1)) (d : ℕ) :
    total u d * (volume r (d+1) : ℝ) ≤ total z (d+1) * (volume r d : ℝ) := by
  induction d with
  | zero =>
    have he := edge_ratio u z hz h1 0
    have hf := total_mono h0 0
    rw [volume_succ,volume_zero,total_succ]
    simp only [total_zero,Nat.choose_zero_right,Nat.cast_add,Nat.cast_one] at he hf ⊢
    linarith
  | succ d ih =>
    by_cases hr : d+1 ≤ r
    · have hvol := volume_step r d
      rw [volume_succ r (d+1)] at hvol
      have hc : r.choose (d+2) * volume r d ≤ r.choose (d+1) * volume r (d+1) := by
        conv_rhs at hvol => lhs; rw [volume_succ]
        simp only [Nat.add_mul,Nat.mul_comm (volume r (d+1))] at hvol
        exact Nat.add_le_add_iff_left.mp hvol
      rw [total_succ u d,total_succ z (d+1),volume_succ r (d+1),Nat.cast_add]
      exact advance (w := (volume r d : ℝ)) (b := (r.choose (d+1) : ℝ))
        (by rw [volume_succ,Nat.cast_add]) (by exact_mod_cast Nat.choose_pos hr)
        (by positivity) (by positivity) (by exact_mod_cast hc) ih
        (by rw [← total_succ]; exact total_mono h0 _)
        (edge_ratio u z hz h1 _)
    rw [volume_succ r (d+1),Nat.choose_eq_zero_of_lt (by omega),Nat.add_zero]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [total_succ z (d+1)]
    exact le_add_of_le_of_nonneg (total_mono h0 _) (band_nonneg hz _)

end LogRank.Layers.Shadow

namespace LogRank.Layers

open Finset Halo
variable {r d : ℕ}

theorem weighted_shadow_up (u z : (Fin r → ZMod 2) → ℝ) (_hu : ∀ x, 0 ≤ u x)
    (hz : ∀ x, 0 ≤ z x)
    (hd : ∀ x, d < cubeWeight x → u x = 0) (h0 : ∀ x, u x ≤ z x)
    (h1 : ∀ x (j : Fin r), x j = 0 → u x ≤ z (x + Pi.single j 1)) :
    (∑ x, u x) * (volume r (d+1) : ℝ) ≤ (∑ x, z x) * (volume r d : ℝ) := by
  have hu : Shadow.total u d = ∑ x, u x := by
    apply sum_congr rfl
    intro x _
    split
    · rfl
    exact (hd x (by omega)).symm
  have he : Shadow.total z (d+1) ≤ ∑ x, z x :=
    sum_le_sum fun x _ => by split; exact le_rfl; exact hz x
  rw [← hu]
  exact (Shadow.total_bound u z hz h0 h1 d).trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem weighted_shadow (u z : (Fin r → ZMod 2) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hz : ∀ x, 0 ≤ z x)
    (hd : ∀ x, d < cubeWeight x → u x = 0) (h0 : ∀ x, u x ≤ z x)
    (h1 : ∀ x (j : Fin r), u x ≤ z (x + Pi.single j 1)) :
    (∑ x, u x) * (volume r (d+1) : ℝ) ≤ (∑ x, z x) * (volume r d : ℝ) :=
  weighted_shadow_up u z hu hz hd h0 (fun x j _ => h1 x j)

end LogRank.Layers

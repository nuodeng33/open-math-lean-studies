module

public import RankCompetition.NR01.TransferScaleAngles

/-! For a primitive power k below half the order, the first
negative transformed entries occur at length floor(n/k). -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n k d : ℕ}

structure Hit (n k d : ℕ) : Prop where
  primitive : Nat.Coprime k n
  long : 2 ≤ d
  below : d*k < n
  above : n < (d+1)*k

lemma Hit.half (h : Hit n k d) : 2*k < n :=
  (Nat.mul_le_mul_right k h.long).trans_lt h.below

lemma Hit.pos (h : Hit n k d) : 0 < k := by
  by_contra! hk
  have h' := h.above
  rw [Nat.eq_zero_of_le_zero hk,mul_zero] at h'
  omega

lemma Hit.angle (h : Hit n k d) : 0 < k*theta n ∧ k*theta n < π/2 ∧
    (d:ℝ)*(k*theta n) < π ∧ π < ((d:ℝ)+1)*(k*theta n) := by
  have hn : 0 < n := Nat.zero_lt_of_lt h.below
  have ht := positive_step hn
  have hh := full_turn hn
  have h₁ : (2:ℝ)*k < n := by exact_mod_cast h.half
  have h₂ : (d:ℝ)*k < n := by exact_mod_cast h.below
  have h₃ : (n:ℝ) < (d+1)*k := by exact_mod_cast h.above
  have hk := h.pos
  refine ⟨by positivity,?_,?_,?_⟩
  · linarith [mul_lt_mul_of_pos_right h₁ ht]
  · linarith [mul_lt_mul_of_pos_right h₂ ht]
  linarith [mul_lt_mul_of_pos_right h₃ ht]

lemma Hit.positive (h : Hit n k d) {e : ℕ} (he : 0 < e) (hs : e < d) :
    0 < scaled (k*theta n) e := by
  obtain ⟨ht,h₁,h₂,_⟩ := h.angle
  have hc := cos_pos_of_mem_Ioo (x := (k:ℝ)*theta n) ⟨by linarith [pi_pos],h₁⟩
  have h₃ : (e:ℝ)+1 ≤ d := by exact_mod_cast hs
  have hu := (mul_le_mul_of_nonneg_right h₃ ht.le).trans_lt h₂
  rw [scaled_sin]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hc)
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)))
      (sin_pos_of_pos_of_lt_pi (by positivity) hu)

lemma Hit.negative (h : Hit n k d) : scaled (k*theta n) d < 0 := by
  obtain ⟨ht,h₁,h₂,h₃⟩ := h.angle
  have hc := cos_pos_of_mem_Ioo (x := (k:ℝ)*theta n) ⟨by linarith [pi_pos],h₁⟩
  have hd : 0 < d := by have := h.long;omega
  have hs : sin (((d:ℝ)+1)*(k*theta n)) < 0 := by
    have hh := sin_pos_of_pos_of_lt_pi (x := ((d:ℝ)+1)*(k*theta n)-π)
      (by linarith) (by linarith)
    rw [sin_sub_pi] at hh
    exact neg_pos.mp hh
  rw [scaled_sin]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) hc)
    (sin_pos_of_pos_of_lt_pi (by positivity) h₂)) hs

end RankCompetition.NR01.Transfer.Scale

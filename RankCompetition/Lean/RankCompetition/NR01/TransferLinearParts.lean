module

public import RankCompetition.NR01.TransferMidAngles
public import RankCompetition.NR01.TransferBlocksLower

/-! A matrix summand whose row differences are first harmonics.
The row at a strict transition in the cycle cannot occur at a
second strict transition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Gon Feedback

variable {n : ℕ} {M : Fin n → Fin n → ℝ}

def HarmonicRows (M : Fin n → Fin n → ℝ) :=
  ∀ i j, ∃ a b : ℝ, ∀ k, M i k - M j k = a * cos (ray k) + b * sin (ray k)

structure LinearPart (M : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  center : ∀ i, M i i = 0
  right : ∀ i, M i (after i) = 0
  left : ∀ i, M (before i) i = 0
  harmonic : HarmonicRows M

def changes (M : Fin n → Fin n → ℝ) :=
  univ.filter fun i => 0 < M (before i) (after i)

lemma sin_step (hn : 3 ≤ n) : 0 < sin (2*theta n) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) (positive_step (by omega)))
    (by linarith [theta_lt hn])

lemma sin_after (i : Fin n) (s : ℝ) :
    sin (ray (after i) - s) = sin (ray i - s + 2*theta n) := by
  rw [show ray i - s + 2*theta n = ray i + 2*theta n - s by ring]
  rw [sin_sub,(after_angle i).1,(after_angle i).2,sin_sub]

lemma first_at_zero (a b s : ℝ) (hz : a*cos s + b*sin s = 0) (t : ℝ) :
    a*cos t + b*sin t = (b*cos s - a*sin s)*sin (t-s) := by
  rw [sin_sub]
  linear_combination (cos t*cos s + sin t*sin s) * hz -
    (a*cos t+b*sin t) * Real.cos_sq_add_sin_sq s

namespace LinearPart

variable (h : LinearPart M)
include h

lemma transition (hn : 3 ≤ n) {i} (hi : i ∈ changes M) :
    ∃ a : ℝ, 0 < a ∧ ∀ k, M (before i) k - M i k = a * sin (ray k - ray i) := by
  obtain ⟨a,b,he⟩ := h.harmonic (before i) i
  have hz : a*cos (ray i)+b*sin (ray i) = 0 := by rw [← he,h.left,h.center,sub_zero]
  have ht (k) : M (before i) k - M i k =
      (b*cos (ray i) - a*sin (ray i))*sin (ray k-ray i) :=
    (he k).trans (first_at_zero _ _ _ hz _)
  refine ⟨_,?_,ht⟩
  have hp := ht (after i)
  rw [h.right,sub_zero,sin_after,sub_self,zero_add] at hp
  exact pos_of_mul_pos_left (hp ▸ (mem_filter.mp hi).2) (sin_step hn).le

lemma half (hn : 3 ≤ n) {i} (hi : i ∈ changes M) (j) (hz : M i j = 0) :
    0 ≤ sin (ray j-ray i) := by
  obtain ⟨a,ha,he⟩ := h.transition hn hi
  have hh := he j
  rw [hz,sub_zero] at hh
  exact nonneg_of_mul_nonneg_right (hh ▸ h.nonneg _ _) ha

lemma distinct (hn : 3 ≤ n) {i j} (hi : i ∈ changes M) (hj : j ∈ changes M)
    (he : M i = M j) : i = j := by
  have h₁ := h.half hn hi j (by rw [he,h.center])
  have h₂ := h.half hn hj i (by rw [← he,h.center])
  rw [← neg_sub (ray j) (ray i),sin_neg] at h₂
  have hz : sin (ray j-ray i) = 0 := by linarith
  have h₃ := h.half hn hi (after j) (by rw [he,h.right])
  rw [sin_after,sin_add,hz,zero_mul,zero_add] at h₃
  have hp := nonneg_of_mul_nonneg_left h₃ (sin_step hn)
  have hcos : cos (ray j-ray i) = 1 := by
    nlinarith only [Real.cos_sq_add_sin_sq (ray j-ray i),hz,hp]
  have hh : ray j = ray j-ray i+ray i := by ring
  symm
  apply root_inj n
  apply Complex.ext
  · rw [root_re,root_re,hh,cos_add,hcos,hz,one_mul,zero_mul,sub_zero]
  rw [root_im,root_im,hh,sin_add,hcos,hz,one_mul,zero_mul,zero_add]

end LinearPart
end RankCompetition.NR01.Transfer

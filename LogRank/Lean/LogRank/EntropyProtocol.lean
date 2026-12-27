module

public import LogRank.EntropyDiscount

/-! A protocol of depth D bounds the information ratio by
1 + D log 2. This direction needs no closeness to uniform. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Y → Bool} {b : Bool} {H D : ℕ}

theorem Restrained.cost (h : Restrained f b p q H) (hp : Law p) (hq : Law q)
    (h₁ : ∀ i, 0 < p i) (h₂ : ∀ i, 0 < q i)
    (hi : 0 < interaction (bad f b) p q) {C : ℝ} (hc : 1 ≤ C)
    (hz : Cost (yes f b) C) : (H:ℝ) ≤ 1+Real.log C := by
  let s := interaction (bad f b) p q
  let W := residual (bad f b) p q
  have hn : 0 < s := hi
  have ha := area_pos X Y
  have hdisc := h.discount h₁ h₂ hi
  have he := hz _ _ (div_nonneg (mul_pos hi ha).le (by linarith : 0 ≤ C))
    (hdisc C hc) univ univ
  rw [mul_div_cancel₀ _ (by linarith : C ≠ 0)] at he
  have ht : mass (pair p q * (yes f b*W)) = s*area X Y :=
    (div_eq_iff ha.ne').mp (interaction_eq hp hq f b)
  have hm : mass (pair p q * yes f b) ≤ area X Y := by
    rw [← mass_pair hp hq]
    apply mass_mono
    intro i j
    exact mul_le_of_le_one_right (mul_nonneg (hp.pos i) (hq.pos j)) (by
      unfold yes; split <;> norm_num)
  have hh : (H:ℝ)*mass (pair p q*(yes f b*W)) -
      Real.log C*s*mass (pair p q*yes f b) ≤ s*area X Y := by
    apply le_trans _ he
    apply le_of_eq
    simp only [mass,box,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold W s; ring
  rw [ht] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hn ha)
  linarith only [hh,mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.log_nonneg hc) hn.le)]

theorem Restrained.protocol (h : Restrained f b p q H) (hp : Law p) (hq : Law q)
    (h₁ : ∀ i, 0 < p i) (h₂ : ∀ i, 0 < q i)
    (hi : 0 < interaction (bad f b) p q) (hf : Computes f D) :
    H ≤ D+1 := by
  obtain ⟨P,rfl,hd⟩ := hf
  have he := h.cost hp hq h₁ h₂ hi (one_le_pow₀ (by norm_num)) (leaf_cost P b)
  rw [Real.log_pow] at he
  have hm : (H:ℝ) ≤ (P.depth:ℝ)+1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [he,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) P.depth)]
  exact (show H ≤ P.depth+1 by exact_mod_cast hm).trans (Nat.succ_le_succ hd)

end LogRank.Signal

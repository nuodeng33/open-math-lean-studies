module

public import CoinLine

@[expose] public section

/-! A deterministic strengthening of the step in Proposition 2.
We let the *new* readout vanish: strictness of the surviving gate suffices. -/
open MAIS.O8PureMask
noncomputable section
namespace MAIS.CoinLine
variable {L m : ℕ} {S : Net m} {η : ℝ}

def Large (L : ℕ) (η : ℝ) : Prop :=
  2 * (L : ℝ) / Real.sqrt (1 + (L : ℝ)^2) ≤ η

theorem large_residual (hη : 0 < η) (hlarge : Large L η)
    (h : ¬recruited L S) (i : Fin L) :
    1 ≤ (η * beta S i)^2 * ip (train i) (train i) := by
  have hL := Lpos i
  have hs : 0 < Real.sqrt (1 + (L : ℝ)^2) := Real.sqrt_pos.mpr (by positivity)
  have hh : 1 ≤ η * beta S i * Real.sqrt (1 + (L : ℝ)^2) := calc
    _ = (2 * (L : ℝ)) * (1 / (2 * (L : ℝ))) := by
      rw [mul_one_div, div_self (by positivity)]
    _ ≤ (η * Real.sqrt (1 + (L : ℝ)^2)) * beta S i :=
      mul_le_mul ((div_le_iff₀ hs).mp hlarge) (beta_lb h i) (by positivity)
        (mul_nonneg hη.le hs.le)
    _ = _ := by ring
  have hsq := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simp only [ip, train, pow_two]
  nlinarith only [sq_nonneg (i.val : ℝ)]

/-- The published scalar lemma was strict on both sides. Move z towards
the strictly smaller h A d to use it even when h z = A. -/
theorem weak_exclusion {A z₀ h d : ℝ} (hz : 0 < z₀) (hh : 0 < h)
    (hlarge : 1 ≤ h ^ 2 * d) (ha : h * z₀ ≤ A) (hg : h * A * d < z₀) :
    False := by
  have h₁ : (h * A * d + z₀) / 2 < z₀ := by linarith only [hg]
  exact no_negative_live_survivor ((mul_pos hh hz).trans_le ha) hh.le hlarge
    ((mul_lt_mul_of_pos_left h₁ hh).trans_le ha) (by linarith only [hg])

theorem readout_increment (hη : 0 ≤ η) (j : Fin m) (i : Fin L)
    (hi : 0 < z (S j).2 i) :
    (S j).1 + η * (beta S i * z (S j).2 i) ≤ (step L η S j).1 := by
  rw [readout_eq]
  exact add_le_add (le_refl ((S j).1)) (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k : Fin L => beta S k * z (S j).2 k)
    (fun k hk => mul_nonneg (beta_pos S k).le (mem_mask.mp hk).le)
    (mem_mask.mpr hi)) hη)

theorem no_recruitment_dead (hη : 0 < η) (hlarge : Large L η)
    (h₀ : ¬recruited L S) (h₁ : ¬recruited L (step L η S)) :
    dead L (step L η S) := by
  intro j i
  by_contra! hi'
  have ha' : (step L η S j).1 ≤ 0 := not_lt.mp fun ha => h₁ ⟨j, i, ha, hi'⟩
  have ha := (readout_le L hη.le S j).trans ha'
  have hi : 0 < z (S j).2 i := hi'.trans_le (gate_ge hη.le ha (fun k => ip_train k i))
  apply weak_exclusion (A := -(S j).1) hi (mul_pos hη (beta_pos S i))
    (large_residual hη hlarge h₀ i)
  · linarith only [(readout_increment hη.le j i hi).trans ha']
  · have single : beta S i * ip (train i) (train i) ≤
        ∑ k ∈ mask L (S j).2, beta S k * ip (train k) (train i) :=
      Finset.single_le_sum (f := fun k => beta S k * ip (train k) (train i))
        (fun k _ => mul_nonneg (beta_pos S k).le (zero_le_one.trans (ip_train k i)))
        (mem_mask.mpr hi)
    have hdec := mul_le_mul_of_nonpos_left single
      (mul_nonpos_of_nonneg_of_nonpos hη.le ha)
    unfold z at hi' ⊢
    rw [gate_eq] at hi'
    linarith only [hi', hdec]

theorem one_update_fixed (hη : 0 < η) (hlarge : Large L η)
    (h₀ : ¬recruited L S) (h₁ : ¬recruited L (step L η S)) :
    step L η (step L η S) = step L η S :=
  frozen (no_recruitment_dead hη hlarge h₀ h₁)

#print axioms no_recruitment_dead
#print axioms one_update_fixed
end MAIS.CoinLine

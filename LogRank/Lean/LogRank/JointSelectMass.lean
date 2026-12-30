module

public import LogRank.JointSelectBasic
public import LogRank.Growth

/-! Keep a positive mass of moderately priced letters. A small surviving
set must contain a letter with large density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.JointSelect

open Finset
open scoped Classical
variable {X : Type} [Fintype X] [Nonempty X] {m : ℕ}
  {u a : X → ℝ} {z : ℝ}

def good (u a : X → ℝ) (z : ℝ) :=
  univ.filter fun i => 1/64 ≤ u i ∧ a i ≤ 11/10*z

theorem good_mass (hu : ∀ x, 0 ≤ u x) (ha : ∀ x, 0 ≤ a x)
    (h₁ : ∑ x, u x = (Fintype.card X:ℝ))
    (h₃ : ∑ x, u x * a x = (Fintype.card X:ℝ)*z) :
    (Fintype.card X:ℝ) ≤ 64 * ∑ i ∈ good u a z, u i := by
  have hn : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hnn (i : X) : 0 ≤ u i * a i := mul_nonneg (hu i) (ha i)
  have hz : 0 ≤ z :=
    nonneg_of_mul_nonneg_right ((sum_nonneg (s := univ) fun i _ => hnn i).trans_eq h₃) hn
  let c := (11:ℝ)/10*z
  have hc : 0 ≤ c := by unfold c; positivity
  have h (i : X) : u i ≤
      (if 1/64 ≤ u i ∧ a i ≤ 11/10*z then u i else 0) + 1/64 + u i * a i / c := by
    have hv := div_nonneg (hnn i) hc
    split
    next => linarith only [hv]
    next ht =>
      by_cases hi : 1/64 ≤ u i
      · have he : c < a i := lt_of_not_ge (fun h => ht ⟨hi,h⟩)
        rcases hz.eq_or_lt with h₀|h₀
        · have hl : u i * a i ≤ 0 := by
            have hsum := single_le_sum (f := fun x => u x * a x)
              (fun x _ => hnn x) (mem_univ i)
            rwa [h₃,← h₀,mul_zero] at hsum
          exact False.elim ((mul_pos (by linarith only [hi] : 0 < u i)
            (hc.trans_lt he)).not_ge hl)
        have hh : u i ≤ u i * a i / c :=
          (le_div_iff₀ (by unfold c; positivity : 0 < c)).mpr
            (mul_le_mul_of_nonneg_left he.le (hu i))
        linarith only [hh]
      linarith only [hi,hv]
  have hd : (Fintype.card X:ℝ)*z/c ≤ (Fintype.card X:ℝ)*(10/11) := by
    rcases hz.eq_or_lt with h₀|h₀
    · rw [← h₀,mul_zero,zero_div]
      positivity
    rw [div_le_iff₀ (by unfold c; positivity : 0 < c)]
    unfold c
    exact le_of_eq (by ring)
  have hd' : (∑ i, u i * a i / c) = (Fintype.card X:ℝ)*z/c := by
    simp only [div_eq_mul_inv,← sum_mul,h₃]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [h₁,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,card_univ,
    nsmul_eq_mul,hd'] at hs
  unfold good
  linarith only [hs,hd,hn]

theorem good_nonempty (h : (Fintype.card X:ℝ) ≤ 64 * ∑ i ∈ good u a z, u i) :
    (good u a z).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,mul_zero] at h
  exact (Nat.cast_pos.mpr Fintype.card_pos).not_ge h

omit [Nonempty X] in
theorem heavy (h : (Fintype.card X:ℝ) ≤ 64 * ∑ i ∈ good u a z, u i)
    (hs : 2^(2*m+6)*(good u a z).card < Fintype.card X) :
    ∃ i ∈ good u a z, (4:ℝ)^m ≤ u i := by
  by_contra! he
  have hu : (∑ i ∈ good u a z, u i) ≤ (good u a z).card * (4:ℝ)^m := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := good u a z) (fun i hi => (he i hi).le))
  have h₀ : (64:ℝ) * ((good u a z).card * (4:ℝ)^m) < (Fintype.card X:ℝ) := by
    have h₁ : 64*((good u a z).card * 4^m) < Fintype.card X := by
      rw [pow_add,pow_mul] at hs
      norm_num at hs
      exact lt_of_eq_of_lt (by ring) hs
    exact_mod_cast h₁
  exact h₀.not_ge (h.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

end LogRank.JointSelect

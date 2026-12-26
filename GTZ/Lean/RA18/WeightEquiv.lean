module

public import RA18.WeightCopies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite family of losing selections still loses after a common
small downward rescaling of the weights. This closes the endpoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}

theorem lower_cut (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (h : ¬ Selects A w) (S : Finset (Finset ι)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ I ∈ S, I.card = r → ¬ Wins A (fun i => t*w i) I := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  | @insert I S _ ih =>
    obtain ⟨t,ht,ht',hs⟩ := ih
    by_cases hc : I.card = r
    · have hn : ¬ Wins A w I := fun hi => h ⟨I,hc,hi⟩
      unfold Wins at hn
      push Not at hn
      obtain ⟨x,hx⟩ := hn
      let a := ∑ i, w i * ((A *ᵥ x) i)^2
      let b := ∑ i ∈ I, ((A *ᵥ x) i)^2
      have hb : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
      have ha : 0 < a := hb.trans_lt hx
      have hq : b/a < 1 := (div_lt_iff₀ ha).mpr (by rw [one_mul]; exact hx)
      obtain ⟨u,h₁,h₂⟩ := exists_between (max_lt ht' hq)
      have htu := (le_max_left t (b/a)).trans h₁.le
      refine ⟨u,ht.trans_le htu,h₂,fun J hJ hj hw => ?_⟩
      rcases mem_insert.mp hJ with rfl|hJ
      · have hw' := hw x
        simp only [mul_assoc,← mul_sum] at hw'
        exact (not_le_of_gt ((div_lt_iff₀ ha).mp
          ((le_max_right t (b/a)).trans_lt h₁))) hw'
      apply hs J hJ hj
      intro y
      have hy := hw y
      simp only [mul_assoc,← mul_sum] at hy ⊢
      by_cases hp : 0 ≤ ∑ i, w i * ((A *ᵥ y) i)^2
      · exact (mul_le_mul_of_nonneg_right htu hp).trans hy
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_ge hp))
        (sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨t,ht,ht',fun J hj he => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · contradiction
    exact hs J hj he

theorem weighted_of_original (h : Original) (hr : 1 ≤ r) : Weighted r := by
  intro κ _ A w hi hw ht
  classical
  by_contra he
  obtain ⟨t,hp,hu,hs⟩ := lower_cut A w he univ
  have hsum : ∑ i, t*w i < 1 := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right hp.le ht).trans_lt hu
  obtain ⟨I,hI,hW⟩ := strict h hr A _ hi (fun i => mul_pos hp (hw i)) hsum
  exact hs I (mem_univ I) hI hW

theorem original_iff_weighted : Original ↔ ∀ r : ℕ, 1 ≤ r → Weighted r :=
  ⟨fun h _ hr => weighted_of_original h hr,original_of_weighted⟩

end RA18.Weight

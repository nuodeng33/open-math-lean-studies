module

public import LogRank.MotionPartners

/-! Extra slack permits selecting individual starting points with a small average response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

open Module
variable {I : Type} [Fintype I] {S : Finset Y} {u : Y → Fin h → ℝ}

theorem twice (hs : S.Nonempty) (hu : ∀ y ∈ S, en (u y) = 1)
    (ht : Periods.Thin m S u) (U : I → Angle.Functions (Fin h))
    (hd : ∀ i, 8*finrank ℝ (U i) ≤ h) (hc : 128*Fintype.card I ≤ 2^m) :
    ∃ E : Matrix (Fin m → Fin h) (Fin m → Fin h) ℝ, Contractive E ∧ Eᵀ = E ∧
      (∀ w, 0 ≤ response E w) ∧
      avg S (fun y => response E (mono (u y) m)) ≤ 1/64 ∧
      (∀ y ∈ S, ∀ i, u y ∈ U i → 1/2 ≤ response E (mono (u y) m)) := by
  let F (i) := Classical.choice (Angle.frameOfSpace (U i))
  obtain ⟨E,he,ht',hn,hl,hh⟩ :=
    effect (fun i => lift (F i).op m) (fun i => lift_short _ _)
  refine ⟨E,he,ht',hn,?_,?_⟩
  · apply (avg_mono (U := S) (fun y _ => hl (mono (u y) m))).trans
    rw [avg_sum]
    apply (sum_le_card_nsmul _ _ (2 / (2:ℝ)^m)
      (fun i _ => lift_mean hs hu ht (hd i) (F i))).trans
    rw [card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp : 128*(Fintype.card I:ℝ) ≤ 2^m := by exact_mod_cast hc
    linarith only [hp]
  intro y hy i hi
  have hk := hh (mono (u y) m) i (by rw [lift_action,(F i).fix hi])
  rw [en_mono,hu _ hy,one_pow] at hk
  linarith only [hk]


theorem half_good (hs : S.Nonempty) {g : Y → ℝ} (hn : ∀ a, 0 ≤ g a)
    (hg : avg S g ≤ 1/64) : S.card ≤ 2 * (S.filter fun y => g y ≤ 1/32).card := by
  let B := S.filter fun y => g y ≤ 1/32
  have hh : (∑ _a ∈ S \ B, (1/32:ℝ)) ≤ ∑ a ∈ S, g a := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S \ B ⊆ S from sdiff_subset) (fun a _ _ => hn a))
    apply sum_le_sum
    intro a ha
    exact le_of_not_ge fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hl := mul_le_mul_of_nonneg_left hg (card_real hs).le
  rw [avg_times hs] at hl
  rw [sum_const,nsmul_eq_mul] at hh
  have ht : 2 * ((S \ B).card:ℝ) ≤ S.card := by linarith only [hl,hh]
  have h : 2 * (S \ B).card ≤ S.card := by exact_mod_cast ht
  have := card_sdiff_add_card_eq_card (show B ⊆ S from filter_subset _ _)
  change S.card ≤ 2 * B.card
  omega

theorem fitted (c : ℕ) : 128 * Fintype.card (Codes c) ≤ 2^power (c+1) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (by unfold power;omega :
    1+power c ≤ power (c+1)))
  rw [pow_add,pow_one,show 128=2*64 by decide,mul_assoc]
  exact Nat.mul_le_mul_left _ (codes_card c)

end LogRank.Motion

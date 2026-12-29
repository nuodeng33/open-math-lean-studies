module

public import LogRank.RootTableStart

/-! A small spectral sum pays for actual responses on at least half of the selected panel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

omit [Fintype X] [Fintype Y] in
theorem mean_cap (h : value z T ≤ k) :
    Moment.avg T (fun y => z y ⬝ᵥ z y) ≤ (k:ℝ)^2 := by
  let W := StatePick.view z T
  change RootPrice.budget (RootPrice.roots W) ≤ (k:ℝ) at h
  rw [← trace_identity,← W.sum_d]
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero] at h
    apply le_trans (b := ∑ _ : I, (0:ℝ)) _ (by simp)
    apply sum_le_sum
    intro i _
    have he := single_le_sum (f := fun i => RootPrice.roots W i ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ i)
    have h0 := le_antisymm (he.trans h) (sq_nonneg _)
    rw [← RootPrice.cube W i,eq_zero_of_pow_eq_zero h0]
    simp
  calc
    _ ≤ ∑ i, (k:ℝ)*RootPrice.roots W i ^ 2 := by
      apply sum_le_sum
      intro i _
      have he := single_le_sum (f := fun i => RootPrice.roots W i ^ 2)
        (fun i _ => sq_nonneg _) (mem_univ i)
      have hc : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hb := he.trans h
      rw [← RootPrice.cube W i,pow_succ',mul_comm (k:ℝ),mul_comm (RootPrice.roots W i)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left h (by positivity)

omit [Fintype I] [Fintype Y] in
theorem half [Nonempty X] (hT : T.Nonempty) {g : X → Y → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) (hl : 0 < l)
    (hb : Moment.avg T (fun y => mean (fun x => g x y)) ≤ l) :
    Fintype.card X*T.card ≤ 2*∑ x, (T.filter fun y => g x y ≤ 2*l).card := by
  have hh : (∑ x, ∑ y ∈ T, g x y) ≤ (Fintype.card X:ℝ)*(T.card*l) := by
    simp only [Moment.avg,as_sum,← sum_div] at hb
    rw [div_le_iff₀ (StatePick.card_pos hT),
      div_le_iff₀ (by positivity : 0 < (Fintype.card X:ℝ)),sum_comm] at hb
    linarith only [hb]
  let G := fun x => T.filter fun y => g x y ≤ 2*l
  have hp (x : X) :
      (T.card:ℝ)*(2*l) ≤ (G x).card*(2*l) + ∑ y ∈ T, g x y := by
    calc
      _ = ∑ _ ∈ T, 2*l := by simp
      _ ≤ ∑ y ∈ T, ((if g x y ≤ 2*l then 2*l else 0) + g x y) := by
        apply sum_le_sum
        intro y _
        split
        · exact le_add_of_nonneg_right (hg x y)
        · simp; exact le_of_not_ge ‹¬ _›
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [G]
  have h := sum_le_sum (s := univ) fun x _ => hp x
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul] at h
  have h' : (Fintype.card X:ℝ)*T.card ≤ 2*∑ x, ((G x).card:ℝ) := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hh,h]
  exact_mod_cast h'

end LogRank.RootTable

module

public import LogRank.SampleLevel

/-! Luo (5.2), first for two sections and then for arbitrary tensor tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

def both (U : Finset Y) (g : Y → Y → ℝ) := avg U (fun i => avg U (g i))

theorem both_prod (U : Finset Y) (g : Y → Y → ℝ) :
    both U g = avg (U ×ˢ U) (fun p => g p.1 p.2) := by
  simp only [both,avg,← Finset.sum_div,sum_product,card_product,Nat.cast_mul]
  ring

theorem controlled_tail {g : Y → Y → ℝ} (hu : U.Nonempty) (hk : 0 < K)
    (h₁ : ∀ i, Controlled K U (g i)) (h₂ : ∀ j, Controlled K U (fun i => g i j))
    (hg : both U g ≤ K⁻¹) (s : ℝ) :
    both U (fun i j => if 10+6*s < K*g i j then 1 else 0) ≤ 2 * exp (-s) := by
  let b (i : Y) := avg U (g i)
  have hb : Controlled K U b := Controlled.average hu h₂
  have hh : K * avg U b ≤ 1 := (mul_le_mul_of_nonneg_left hg hk.le).trans_eq
    (mul_inv_cancel₀ hk.ne')
  have ho := hb.tail hu s (z := 4+2*s) (by linarith only [hh])
  have hi (i : Y) : avg U (fun j => if 10+6*s < K*g i j then (1:ℝ) else 0) ≤
      (if 4+2*s < K*b i then (1:ℝ) else 0) + exp (-s) := by
    split
    · apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
      exact avg_le hu fun j _ => by split <;> norm_num
    rename_i h
    rw [zero_add]
    apply (h₁ i).tail hu s
    unfold b at h
    linarith only [h]
  have ht := avg_mono (U := U) fun i _ => hi i
  rw [avg_add,avg_const hu] at ht
  unfold both
  linarith only [ht,ho]

variable {Q : Matrix J (I × I) ℝ}

theorem Regular.pair_tail (h : Regular K w U) (hK : 1 < K)
    (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) (hQ : Contractive Q)
    (hg : avg U (fun i => avg U (paired Q w i)) ≤ K⁻¹) (s : ℝ) :
    avg U (fun i => avg U (fun j => if 10+6*s < K*paired Q w i j then 1 else 0)) ≤
      2 * exp (-s) := by
  have hk := zero_lt_one.trans hK
  apply controlled_tail h.1 hk _ _ hg s
  · intro i
    simpa only [← paired_left] using h.controlled hk (hQ.left (hw i))
  intro j
  simpa only [← paired_right] using h.controlled hk (hQ.right (hw j))

theorem Regular.pair_card (h : Regular K w U) (hK : 1 < K)
    (hw : ∀ i, w i ⬝ᵥ w i ≤ 1) (hQ : Contractive Q)
    (hg : avg U (fun i => avg U (paired Q w i)) ≤ K⁻¹) (s : ℝ) :
    (((U ×ˢ U).filter (fun p => 10+6*s < K*paired Q w p.1 p.2)).card : ℝ) ≤
      2 * exp (-s) * (U.card:ℝ)^2 := by
  have he := h.pair_tail hK hw hQ hg s
  change both U (fun i j => if 10+6*s < K*paired Q w i j then 1 else 0) ≤ _ at he
  rw [both_prod,avg_flag,card_product,Nat.cast_mul,← sq] at he
  exact (div_le_iff₀ (sq_pos_of_pos (card_real h.1))).mp he

end LogRank.Moment

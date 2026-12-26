module

public import RankCompetition.NR01.TransferArcProducts

/-! Any alternating cycle of tight cells whose angular gaps
sum to one full revolution has all gaps strictly shorter than
a half revolution at odd order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open OddPower

variable {n : ℕ} {I : Type*} [Fintype I]

lemma whole_turn (hn : 3 ≤ n) (hm : 2 ≤ Fintype.card I) (f g : I → ℝ)
    (hf : ∀ i, 3*theta n ≤ f i) (hg : ∀ i, 3*theta n ≤ g i)
    (he : (∑ i, f i) + ∑ i, g i = 2*π)
    (hp : ∏ i, gain n (f i) = ∏ i, gain n (g i)) (j : I) : f j < π := by
  by_contra! h
  let S := (univ : Finset I).erase j
  have hs : S.Nonempty := by
    apply card_pos.mp
    rw [show S = univ.erase j from rfl,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have ht : (univ : Finset I).card = S.card + 1 :=
    (card_erase_add_one (mem_univ j)).symm
  have hu : 2*π - f j = (∑ i ∈ S, f i) + ∑ i, g i := by
    have hh : f j + ∑ i ∈ S, f i = ∑ i, f i := add_sum_erase _ _ (mem_univ j)
    linarith
  have hl := closing hn S univ f g hs ht (fun i _ => hf i) (fun i _ => hg i)
    hu (by linarith)
  have hw : gain n (2*π - f j) = gain n (f j) := by rw [gain,gain,cos_two_pi_sub]
  rw [hw,← hp] at hl
  exact hl.ne (mul_prod_erase univ (fun i => gain n (f i)) (mem_univ j))

lemma transfer_gain (ho : Odd n) (a b d : I → Fin n) (f g : I → ℝ)
    (hf : ∀ i, slack n (a i) (b i) = cos (theta n) - cos (f i))
    (hg : ∀ i, slack n (a i) (d i) = cos (theta n) - cos (g i))
    (he : ∏ i, slack n (a i) (b i) = ∏ i, slack n (a i) (d i))
    (hz : ∏ i, slack n (a i) (b i) ≠ 0) :
    ∏ i, gain n (f i) = ∏ i, gain n (g i) := by
  have h := product_transfer ho univ a b a d he hz
  have h₁ (i) : gain n (f i) = companion n (a i) (b i) / (2*cos (theta n)) := by
    rw [companion,hf,gain]
    ring
  have h₂ (i) : gain n (g i) = companion n (a i) (d i) / (2*cos (theta n)) := by
    rw [companion,hg,gain]
    ring
  simp only [h₁,h₂,prod_div_distrib,h]

theorem tight_cycle (ho : Odd n) (hn : 3 ≤ n) (hm : 2 ≤ Fintype.card I)
    (a b : I → Fin n) (σ : I ≃ I) (u v : Fin n → ℝ) (f g : I → ℝ)
    (hf : ∀ i, 3*theta n ≤ f i ∧ slack n (a i) (b i) = cos (theta n) - cos (f i))
    (hg : ∀ i, 3*theta n ≤ g i ∧ slack n (a i) (b (σ i)) = cos (theta n) - cos (g i))
    (ht : ∀ i, u (a i)*v (b i) = slack n (a i) (b i))
    (hs : ∀ i, u (a i)*v (b (σ i)) = slack n (a i) (b (σ i)))
    (hz : ∀ i, 0 < slack n (a i) (b i))
    (he : (∑ i, f i) + ∑ i, g i = 2*π) : ∀ i, f i < π ∧ g i < π := by
  have hp : ∏ i, slack n (a i) (b i) = ∏ i, slack n (a i) (b (σ i)) := by
    simp only [← ht,← hs,prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun i => v (b i))]
  have hh := transfer_gain ho a b (fun i => b (σ i)) f g
    (fun i => (hf i).2) (fun i => (hg i).2) hp (prod_pos fun i _ => hz i).ne'
  exact fun i => ⟨whole_turn hn hm f g (fun i => (hf i).1) (fun i => (hg i).1) he hh i,
    whole_turn hn hm g f (fun i => (hg i).1) (fun i => (hf i).1) ((add_comm _ _).trans he) hh.symm i⟩

end RankCompetition.NR01.Transfer.Arc

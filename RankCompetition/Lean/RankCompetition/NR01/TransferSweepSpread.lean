module

public import RankCompetition.NR01.TransferSweepCapacity

/-! Two vectors in the overlap of the two column spans give
a projective coordinate on the rows. Every level of any ratio
has bounded size, with the same bound on the common zero set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} {p : Pair n r} {B : Finset (Fin r)}

def common (p : Pair n r) (B : Finset (Fin r)) :=
  blockSpan p B ⊓ blockSpan p Bᶜ

structure Spread (p : Pair n r) (B : Finset (Fin r)) (a b : Fin n → ℝ) : Prop where
  left : a ∈ common p B
  right : b ∈ common p B
  vanishing : ∀ i, a i = 0 → b i = 0
  zeros : ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → (loss a b s t).card ≤ allowance B.card Bᶜ.card

variable [NeZero n]

theorem common_spread (p : Pair n r) (B : Finset (Fin r)) (hn : 4 ≤ n) :
    ∃ a b, Spread p B a b := by
  obtain ⟨φ,hφ,ψ,hψ,hz,hu⟩ := two_tests hn (partialRow p B)
  exact ⟨_,_,partial_both p B hφ,partial_both p B hψ,hz,fun s t h => on_line hn (hu s t h)⟩

variable {a b : Fin n → ℝ}

omit [NeZero n] in
lemma Spread.ratio_count (hs : Spread p B a b) (W : Finset (Fin n)) :
    W.card ≤ (W.image fun i => b i / a i).card * allowance B.card Bᶜ.card := by
  let K := W.image fun i => b i / a i
  let L := fun t => loss a b t (-1)
  have hu : W ⊆ K.biUnion L := by
    intro i hi
    refine mem_biUnion.mpr
      ⟨b i/a i,mem_image_of_mem _ hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    by_cases ha : a i = 0
    · simp [ha,hs.vanishing i ha]
    rw [div_mul_cancel₀ _ ha,neg_one_mul,add_neg_cancel]
  have he := ((card_le_card hu).trans card_biUnion_le).trans
    (sum_le_sum (s := K) fun t _ => hs.zeros t (-1) (Or.inr (by norm_num)))
  simpa only [sum_const,smul_eq_mul] using he

omit [NeZero n] in
lemma allowance_lt (hn : 3 ≤ n) (hr : r < prediction n)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) (h₇ : 7 ≤ r) :
    allowance B.card Bᶜ.card < n := by
  have hc : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  have hu := allowance_capacity (a := B.card) (b := Bᶜ.card) (by omega) (by omega) (by omega)
  rw [hc] at hu
  exact lt_of_not_ge fun h => hr.not_ge (prediction_of_capacity hn
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans hu))

omit [NeZero n] in
lemma Spread.restrict (hs : Spread p B a b) {W : Finset (Fin n)}
    (hw : allowance B.card Bᶜ.card < W.card) :
    ∀ s t : ℝ, (∀ i ∈ W, s*a i+t*b i = 0) → s = 0 ∧ t = 0 := by
  intro s t h
  by_contra! he
  have hne : s ≠ 0 ∨ t ≠ 0 := by tauto
  have hu : W ⊆ loss a b s t := fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩
  exact hw.not_ge ((card_le_card hu).trans (hs.zeros _ _ hne))

end RankCompetition.NR01.Transfer

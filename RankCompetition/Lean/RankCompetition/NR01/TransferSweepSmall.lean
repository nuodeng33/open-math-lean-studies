module

public import RankCompetition.NR01.TransferSweepTable
public import RankCompetition.NR01.OddDual

/-! The remaining small widths. Six labels require the
three-dimensional count on the side of lower dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n]

lemma generic_level {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}
    (hc : Generic W b) {k : ℕ} (hk : k ≤ finrank ℝ W) :
    Fintype.card (Points W b) * central (finrank ℝ W) k ≤ 2*(Fintype.card I).choose k :=
  two_levels (vertices_reversible W b) (fun y => (hc.basis y.property).card) hk

lemma width_three_dim {W : Submodule ℝ (Fin 6 → ℝ)} {b : Fin 6 → ℝ}
    (hc : Generic W b) (hW : NoRay W) (hd : finrank ℝ W ≤ 3)
    (hp : Nonempty (Points W b)) : Fintype.card (Points W b) ≤ 8 := by
  by_cases he : finrank ℝ W ≤ 2
  · let d := finrank ℝ W
    have hw := generic_level hc (show d/2 ≤ d from Nat.div_le_self _ _)
    rw [Fintype.card_fin] at hw
    have hz : 2*Nat.choose 6 (d/2) < 9*central d (d/2) := by
      change d ≤ 2 at he
      interval_cases d <;> decide
    exact le_of_not_gt (fun h => hz.not_ge ((Nat.mul_le_mul_right _ h).trans hw))
  obtain ⟨j,hj,hh⟩ := hc.counts hW (show finrank ℝ W = 3 by omega)
  have ha (i : ℕ) (hi : i ≤ 3) :
      1 + 2*contribution 3 0 i = contribution 3 1 i := by interval_cases i <;> decide
  have heq : ∑ x, (1 + 2*contribution 3 0 (j x)) = ∑ x, contribution 3 1 (j x) :=
    sum_congr rfl fun x _ => ha _ (hj x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    ← hh 0 (by decide),← hh 1 (by decide)] at heq
  have hf : 0 < num W b 0 := card_pos.mpr
    ⟨∅,mem_faces.mpr ⟨card_empty,hp.some,empty_subset _⟩⟩
  have hu := num_le W b 1
  rw [Fintype.card_fin,Nat.choose_one_right] at hu
  omega

theorem six_side (p : Pair n 6) (hn : 3 ≤ n) (hd : finrank ℝ p.dir ≤ 3) : n ≤ 8 := by
  obtain ⟨c,hc,hp,hs⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := hs.embedding hc hp
  have hu := (p.count_le hn).trans (Fintype.card_le_of_embedding e)
  exact hu.trans (width_three_dim hc (p.no_ray hn) hd (Fintype.card_pos_iff.mp (by omega)))

theorem six_small (p : Pair n r) (hn : 3 ≤ n) (hr : r ≤ 6) : prediction n ≤ r := by
  apply prediction_of_capacity hn
  by_cases he : r = 6
  · subst r
    have h : n ≤ 8 := by
      by_cases hd : finrank ℝ p.dir ≤ 3
      · exact six_side p hn hd
      have hh := p.dimension_sum hn
      exact six_side p.flip hn (by omega)
    exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 2)).trans (by decide)
  have h₂ := (p.count_le hn).trans
    (small_space (I := Fin r) (by rw [Fintype.card_fin];omega) _ _)
  rw [Fintype.card_fin] at h₂
  have hu : 3 ≤ r := by
    by_contra! h
    have : levelLimit r ≤ 2 := by interval_cases r <;> decide
    omega
  have hv : 8 * (levelLimit r)^2 ≤ (8+r%2)*2^r := by
    have hl : r ≤ 5 := by omega
    interval_cases r <;> decide
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)).trans hv

end RankCompetition.NR01.Transfer.Fibers

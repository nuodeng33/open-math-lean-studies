module

public import RankCompetition.NR01.TransferSweepSmall
public import RankCompetition.NR01.TransferSweepLarge

/-! A cut with at most a line of intersection forces the
predicted lower bound whenever both sides have size at most
two thirds of the whole. This holds for every polygon size. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} [NeZero n] {p : Pair n r} {B : Finset (Fin r)}

theorem sweep_capacity (hn : 4 ≤ n) (ho : overlap p B ≤ 1)
    {s t : ℕ} (h₁ : SpaceBound B s) (h₂ : SpaceBound ↥(Bᶜ : Finset (Fin r)) t) :
    n + 2 ≤ 2 * (s+t) := by
  obtain ⟨f,hf,hh⟩ := one_line p hn ho
  have hs : Shifted (restrictedMap p B) (restrictedMap p Bᶜ) f univ := by
    intro i _
    obtain ⟨t,ht⟩ := hh i.rev
    refine ⟨fun k => p.U i.rev k.val,fun k => p.U i.rev k.val,t,
      fun k => p.u_nn _ _,fun k => p.u_nn _ _,?_,?_⟩
    · rw [restricted_image,restricted_image,partial_add]
    rw [restricted_image]
    exact ht
  have hu := shifted_two (restricted_positive _ _) (restricted_positive _ _)
    (by omega) hf hs (by rw [card_univ,Fintype.card_fin];omega) h₁ h₂
  simpa only [card_univ,Fintype.card_fin] using hu

theorem lower_sweep (hn : 3 ≤ n) (ho : overlap p B ≤ 1)
    (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) : prediction n ≤ r := by
  by_cases hr : r ≤ 6
  · exact six_small p hn hr
  by_cases he : n = 3
  · subst n
    exact (by decide : prediction 3 ≤ 7).trans (by omega)
  have h₀ : 4 ≤ n := by omega
  have hc : B.card + Bᶜ.card = r := by rw [card_add_card_compl,Fintype.card_fin]
  apply prediction_of_capacity hn
  by_cases h₁ : r ≤ 27
  · have hs := sweep_capacity h₀ ho
      (small_space (I := B) (by rw [Fintype.card_coe];omega))
      (small_space (I := ↥(Bᶜ : Finset (Fin r))) (by rw [Fintype.card_coe];omega))
    rw [Fintype.card_coe,Fintype.card_coe] at hs
    have hu := check_limits ⟨B.card,by omega⟩ ⟨Bᶜ.card,by omega⟩
      (by simp only [hc];exact ha) (by simp only [hc];exact hb)
      (by simp only [hc];omega) (by simp only [hc];exact h₁)
    simp only [hc] at hu
    have h : n ≤ 2*(levelLimit B.card + levelLimit Bᶜ.card)-2 := by omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans hu
  have hs := sweep_capacity h₀ ho (golden_space _) (golden_space _)
  rw [Fintype.card_coe,Fintype.card_coe] at hs
  have hh := third_capacity (a := B.card) (b := Bᶜ.card) (by omega) (by omega) (by omega) hs
  rwa [hc] at hh

theorem necessary_cuts (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n)
    (B : Finset (Fin r)) (ha : 3*B.card ≤ 2*r) (hb : 3*Bᶜ.card ≤ 2*r) :
    2 ≤ overlap p B ∧ 2 ≤ overlap p.flip B :=
  ⟨le_of_not_gt fun h => hr.not_ge (lower_sweep hn (Nat.le_of_lt_succ h) ha hb),
    le_of_not_gt fun h => hr.not_ge (lower_sweep hn (Nat.le_of_lt_succ h) ha hb)⟩

end RankCompetition.NR01.Transfer

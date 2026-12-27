module

public import RankCompetition.NR01.GaleGeomLive

/-!
In widths seven and eight, removing one coordinate would leave too few places for all but two of the polygon columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n r : ℕ} [NeZero n]

def Viable (n r : ℕ) := (r = 7 ∧ 13 ≤ n) ∨ (r = 8 ∧ 17 ≤ n)

open Transfer.Incidence

theorem three_uses (p : Pair n r) (hn : Viable n r)
    {V : Fin n → Fin r → ℝ} (hv : ∀ i k, 0 ≤ V i k)
    (he : ∀ i j, ∑ k, p.H i k * V j k = G i j) (k : Fin r) :
    3 ≤ (univ.filter fun i => V i k ≠ 0).card := by
  unfold Viable at hn
  have hp := room_bound (by omega : 3 ≤ n) p.h_nn hv one_pos
    (fun i j => (he i j).trans (one_mul _).symm) {k}
  have hm : (missing V {k}).card + 3 ≤ n := by
    rw [card_compl,card_singleton,Fintype.card_fin] at hp
    rcases hn with ⟨rfl,hm⟩|⟨rfl,hm⟩
    · have he : (missing V {k}).card ≤ 8 :=
        hp.trans ((room_small (by decide) (by decide)).trans (by decide))
      omega
    have he : (missing V {k}).card ≤ 14 :=
      hp.trans ((room_small (by decide) (by decide)).trans (by decide))
    omega
  have hsize := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => V i k = 0)
  simp only [missing,mem_singleton,forall_eq] at hm
  rw [card_univ,Fintype.card_fin] at hsize
  change 3 ≤ (univ.filter fun i => ¬ V i k = 0).card
  omega

theorem two_negative (p : Pair n r) (hn : Viable n r) {v : Fin r → ℝ}
    (hnz : v ≠ 0) (h : p.flip.image v = 0) :
    2 ≤ (univ.filter fun k => v k < 0).card := by
  by_contra! hle
  obtain ⟨k,hk⟩ : ∃ k, v k < 0 := by
    by_contra! hm
    exact hnz (p.flip.nonnegative_kernel hm h)
  have hpos (l : Fin r) (hl : l ≠ k) : 0 ≤ v l := by
    by_contra! ht
    exact hl (card_le_one.mp (Nat.le_of_lt_succ hle)
      l (mem_filter.mpr ⟨mem_univ _,ht⟩) k (mem_filter.mpr ⟨mem_univ _,hk⟩))
  let V (i : Fin n) (l : Fin r) := p.U i l + (p.U i k / (-v k)) * v l
  have hz (i : Fin n) : V i k = 0 := by
    unfold V
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hk.ne,add_neg_cancel]
  have hv (i : Fin n) (l : Fin r) : 0 ≤ V i l := by
    by_cases e : l = k
    · rw [e,hz]
    exact add_nonneg (p.u_nn _ _) (mul_nonneg
      (div_nonneg (p.u_nn _ _) (neg_pos.mpr hk).le) (hpos _ e))
  have he (i j : Fin n) : ∑ l, p.H i l * V j l = G i j := by
    have h0 : ∑ l, p.H i l * v l = 0 := congrFun h i
    simp only [V,mul_add,sum_add_distrib]
    rw [show (∑ l, p.H i l * p.U j l) = G i j from p.flip.prod i j]
    have ht : (∑ l, p.H i l * (p.U j k / -v k * v l)) = 0 := by
      rw [← mul_zero (p.U j k / -v k),← h0,mul_sum]
      exact sum_congr rfl fun l _ => mul_left_comm _ _ _
    rw [ht,add_zero]
  have hc := three_uses p hn hv he k
  simp [hz] at hc

end RankCompetition.NR01.Gale.Small

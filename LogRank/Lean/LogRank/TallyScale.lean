module

public import LogRank.TallyBook
public import LogRank.EvasiveOne

/-! Unconditional joint extraction from cost and a one-rank test for arbitrary table sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem from_cost (hn : 0 < n)
    (hd : (4*n+8)*min n (height (commMatrix f).rank)+2 < detCommComplexity f) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      (commMatrix (fun i j => f (l i) (e j))).rank = min (2^n) (commMatrix f).rank ∧
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 := by
  by_cases hr : 2^n ≤ (commMatrix f).rank
  · rw [min_eq_left hr]
    exact high hn hr
  have hh : height (commMatrix f).rank ≤ n := by
    by_cases he : (commMatrix f).rank = 0
    · simpa [he,height] using (show 1 ≤ n from hn)
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow he (lt_of_not_ge hr))
  rw [min_eq_right hh] at hd
  apply witness hn (a := true)
  intro hc
  rw [matrix_eq] at hd
  exact hd.not_ge (Panels.one_cover hc).cost_le

theorem universal (hn : 0 < n)
    (hd : (4*n+8)*n+2 < detCommComplexity f) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      (commMatrix (fun i j => f (l i) (e j))).rank = min (2^n) (commMatrix f).rank ∧
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 :=
  from_cost hn ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _).trans_lt hd)

/-- One may choose a larger test rank separately for each rank cap.
There is no requirement of savings on intervening ranks. -/
def UpperTests :=
  ∃ A p : ℕ, ∀ s : ℕ, 2 ≤ s →
    ∃ (r n : ℕ), s ≤ r ∧ r ≤ 2^n ∧ n ≤ A*height s^p ∧ Evasive.Saves r n

theorem tests_bound {A p : ℕ} (h : ∀ s : ℕ, 2 ≤ s →
    ∃ (r n : ℕ), s ≤ r ∧ r ≤ 2^n ∧ n ≤ A*height s^p ∧ Evasive.Saves r n)
    (f : X → Y → Bool) :
    Computes f ((4*A+10)*height (bitMatrix f).rank^(p+1)) := by
  let s := (bitMatrix f).rank
  have hp : 1 ≤ height s := height_pos _
  have hh := Nat.one_le_pow p (height s) hp
  change Computes f ((4*A+10)*height s^(p+1))
  rw [pow_succ]
  by_cases hu : 2 ≤ s
  · obtain ⟨r,n,hr,hm,hb,hs⟩ := h s hu
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at hm;omega)
    have hd := downward hn hm hs (f := f) (by rw [matrix_eq];exact hr)
    rw [matrix_eq] at hd
    apply hd.weaken
    change (4*n+8)*height s+2 ≤ _
    have ht : 4*n+10 ≤ (4*A+10)*height s^p := by
      rw [add_mul, mul_assoc]
      omega
    exact le_trans (b := (4*n+10)*height s) (by rw [add_mul,add_mul];omega)
      ((Nat.mul_le_mul_right _ ht).trans_eq (mul_assoc _ _ _))
  apply (computes_rank_succ _).weaken
  have hj := Nat.le_mul_of_pos_right (4*A+10) (Nat.mul_pos hh hp)
  change s+1 ≤ _
  omega

theorem claim_iff_tests : Claim ↔ UpperTests := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := Evasive.one_of_claim hc
    refine ⟨A,p,fun s hs => ?_⟩
    obtain ⟨n,hb,hm,he⟩ := h s hs
    exact ⟨s,n,le_rfl,hm,hb,he⟩
  rintro ⟨A,p,h⟩
  exact claim_iff_polyCost.mpr ⟨4*A+10,p+1,fun _ _ _ _ f => tests_bound h f⟩

end LogRank.Tally

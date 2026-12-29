module

public import LogRank.EvasiveArea

/-! At a dyadic input size the two-color prefix estimate excludes every saving, including a single bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem upper (g : Fin (2^n) → Fin (2^n) → Bool) :
    detCommComplexity g ≤ n+1 :=
  (computes_row_count g ((Fintype.card_range_le g).trans_eq (Fintype.card_fin _))).cost_le

theorem high {F : Fin (2^n) → Fin (2^n) → Bool} (hb : 0 < b) (hbn : b ≤ n)
    (h : ∀ A B : Finset (Fin (2^n)), 2^n*2^b ≤ A.card*B.card →
      2^b < 2*(commMatrix (Subtable.cut F A B)).rank) :
    n < detCommComplexity F := by
  by_contra! hc
  obtain ⟨P,he,hd⟩ := (computes_iff F).mpr hc
  have ht : P.depth ≤ (n-b)+b := by omega
  obtain ⟨A,B,_,_,ha,hg⟩ := prefix_area P ht univ univ
  rw [card_univ,Fintype.card_fin] at ha
  rw [he] at hg
  have hs : 2^n*2^b ≤ A.card*B.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n-b))
    rwa [mul_left_comm,← pow_add,Nat.sub_add_cancel hbn]
  have hh := h A B hs
  have he' := rank_twice (Subtable.cut F A B)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [pow_succ] at hh hg
  omega

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem maximal {a : Fin (2^n) → X} {e : Fin (2^n) → Y}
    (hr : (commMatrix f).rank = r) (ha : Wide f r 8 a)
    (he : Wide (Function.swap f) r 8 e) (hr' : 2 ≤ r) (hm : r ≤ 2^n) :
    detCommComplexity (fun i j => f (a i) (e j)) = n+1 := by
  let F := fun i j => f (a i) (e j)
  refine le_antisymm (upper F) ?_
  by_cases hc : detCommComplexity F ≤ n
  · have hd := total ((computes_iff F).mpr hc)
    have ht := rank_twice F
    rw [show (commMatrix F).rank = r from full_rank hr ha he] at ht
    have hm' : 2*r ≤ 2^n+1 := by omega
    have hp : 0 < Nat.log 2 r := Nat.log_pos (by decide) hr'
    have hs : Nat.log 2 r ≤ n := by
      have hh := Nat.log_mono_right (b := 2) hm
      rwa [Nat.log_pow (by decide)] at hh
    have h₁ := Nat.pow_log_le_self 2 (by omega : r ≠ 0)
    have h₂ : r < 2*2^Nat.log 2 r := by rw [← pow_succ'];exact lt_two_height _
    exact high hp hs (rectangle hr ha he (Nat.two_pow_pos _) h₁ h₂ hm')
  exact Nat.lt_of_not_ge hc

end LogRank.Evasive

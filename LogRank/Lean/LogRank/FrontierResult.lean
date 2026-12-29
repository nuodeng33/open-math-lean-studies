module

public import LogRank.FrontierCompress

/-! A rank-sensitive necessary condition for the absence of depth-maximal original squares. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem sensitive (ha : Evasive.Avoid f n) (hn : 0 < n) :
    4*(detCommComplexity f:ℝ) ≤ pot n (commMatrix f).rank + 4*endCost n + 8*n := by
  have hk : (commMatrix f).rank ≤ 2^n := (lt_of_not_ge (fun h => Evasive.big hn h ha)).le
  by_cases hd : detCommComplexity f ≤ 2*n
  · have hv : (detCommComplexity f:ℝ) ≤ 2*n := by exact_mod_cast hd
    linarith only [pot_pos hk,hv,Nat.cast_nonneg (α := ℝ) (endCost n)]
  obtain ⟨l,e,hs,hr,hg⟩ := save_short (of_avoid ha (by omega)) hn (lt_of_not_ge hd)
  have hh := short_bound (fit_card n) (fit_card n) hs hn
  have hl : (detCommComplexity f:ℝ) ≤
      detCommComplexity (fun i j => f (l i) (e j))+2*n := by exact_mod_cast hg
  unfold Bound at hh
  linarith only [hh,hl,pot_mono hr hk]

theorem ceiling (hk : k ≤ 2^n) (hn : 0 < n) :
    pot n k + 4*endCost n + 8*n ≤ (n:ℝ)^2 + 68000*n*width n := by
  have he := pot_mono (n := n) hk le_rfl
  have hw : (1:ℝ) ≤ width n := by
    exact_mod_cast (show 1 ≤ width n by have := width_lb n;omega)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold pot at he ⊢
  rw [ell_pow] at he
  unfold top at he ⊢
  unfold endCost
  push_cast at he ⊢
  nlinarith only [he,hw,hp,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (width n)),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) n)]

end LogRank.Frontier

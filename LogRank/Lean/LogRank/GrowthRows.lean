module

public import LogRank.SplitLeverage

/-! Iterated restrictions to bits in potentially different pools of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}

variable {T : Finset Y} {V W : Functions X}

theorem few_slow_rows (hu : 0 < u) (hf : ¬Rich u f)
    (hk : Fintype.card Y ≤ k*T.card) (hs : Splits f T V W)
    (F : Frame V) (G : Frame W) (hd : finrank ℝ W ≤ 2^u) :
    2^u * (slowRows u F G).card ≤ k * Fintype.card X := by
  have h := slow_few hu hf hs F G hd
  have hn : 0 < Fintype.card Y :=
    Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at h; exact Nat.not_lt_zero _ h)
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 2^u * (slowRows u F G).card * (k*T.card) := Nat.mul_le_mul_left _ hk
    _ = k * (2^u * ((slowRows u F G).card * T.card)) := by ring
    _ ≤ k * (Fintype.card X * Fintype.card Y) := Nat.mul_le_mul_left k h.le
    _ = _ := (mul_assoc ..).symm

theorem Frame.constant_start (F : Frame V) (h : (fun _ => (1:ℝ)) ∈ V) (x : X) :
    1 ≤ F.lev x * Fintype.card X := by
  simpa [dotProduct] using F.eval_sq h x

def leverage (V : Functions X) (x : X) : ℝ :=
  (Classical.choice (frameOfSpace V)).lev x

theorem leverage_sum (V : Functions X) :
    ∑ i, leverage V i = (finrank ℝ V:ℝ) := (Classical.choice (frameOfSpace V)).sum

theorem leverage_nonneg (V : Functions X) (i : X) :
    0 ≤ leverage V i := (Classical.choice (frameOfSpace V)).nonneg i

variable {S : ℕ → Finset Y} {L : ℕ → Functions X}

theorem lifted_rows (hu : 0 < u) (hf : ¬Rich u f)
    (h₀ : (fun _ => (1:ℝ)) ∈ L 0)
    (hk : ∀ j < m, Fintype.card Y ≤ k*(S j).card)
    (hs : ∀ j < m, Splits f (S j) (L j) (L (j+1)))
    (hd : ∀ j < m, finrank ℝ (L (j+1)) ≤ 2^u) :
    ∃ B : Finset X, 2^u * B.card ≤ m * k * Fintype.card X ∧
    ∀ x ∉ B, ((u:ℝ)^2)^m ≤ leverage (L m) x * Fintype.card X := by
  classical
  induction m with
  | zero =>
    refine ⟨∅,by simp,fun x _ => ?_⟩
    rw [pow_zero]
    exact (Classical.choice (frameOfSpace (L 0))).constant_start h₀ x
  | succ m ih =>
    obtain ⟨B,hb,hg⟩ := ih (fun j hj => hk j (by omega))
      (fun j hj => hs j (by omega)) (fun j hj => hd j (by omega))
    let F := Classical.choice (frameOfSpace (L m))
    let G := Classical.choice (frameOfSpace (L (m+1)))
    have hh := few_slow_rows hu hf (hk m (by omega)) (hs m (by omega)) F G (hd m (by omega))
    refine ⟨B ∪ slowRows u F G,?_,?_⟩
    · apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
      rw [Nat.mul_add,Nat.succ_mul,Nat.add_mul]
      exact add_le_add hb hh
    intro x hx
    rw [mem_union,not_or] at hx
    have hm : ((u:ℝ)^2)^m ≤ F.lev x * Fintype.card X := hg x hx.1
    have hx' := fun h => hx.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hp : 0 < F.lev x := pos_of_mul_pos_left
      (lt_of_lt_of_le (by positivity) hm) (Nat.cast_nonneg _)
    have ht : (u:ℝ)^2 * F.lev x < G.lev x := lt_of_not_ge (fun h => hx' ⟨hp,h⟩)
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg _)))

end LogRank.Angle

module

public import LogRank.ScoreMoment

/-! After removing any nonnegative portion with a small relative
price, a fixed fraction of the original mass must remain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

variable {L V : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

theorem score_sum (L V : Matrix (Bits d) (Bits d) ℝ) :
    test (L+V) = test L + test V := by
  simp only [test,Matrix.add_apply,mul_add,avg_plus]

theorem score_cheap (hm : 1 ≤ m) (hl : ∀ x y, 0 ≤ L x y)
    (hf : ∀ x y, L x y ≤ 2*exampleTable m x y)
    (hs : ∃ T, Relative L n T)
    (hu : 24*(2*(log n-log (baseMass m))+1) ≤ m) :
    2*test L ≤ weightOf m*(m:ℝ)^3 := by
  obtain ⟨T,ht⟩ := hs
  have hz : 0 ≤ densityOf L := avg_nn (fair_mass _) fun x => avg_nn (fair_mass _) (hl x)
  have hb := price_floor (base_price m n).1 hz (mass_bound hm hf) (base_price m n).2
  have ha := score_bound ht hl
  have he : baseMass m = 3*weightOf m*m^2 := by
    rw [← baseMass_eq hm,Nat.cast_pow]
    ring
  unfold priceAt at hb
  nth_rw 1 [he] at hb
  have hog := mul_le_mul_of_nonneg_left hu (mul_nonneg (weight_pos hm).le (sq_nonneg (m:ℝ)))
  linarith only [ha,hb,hog]

theorem retained_mass (hm : 1 ≤ m) (hg : Near (exampleTable m) (L+V))
    (hl : ∀ x y, 0 ≤ L x y) (hv : ∀ x y, 0 ≤ V x y)
    (hs : ∃ T, Relative L n T)
    (hu : 24*(2*(log n-log (baseMass m))+1) ≤ m) :
    2*baseMass m ≤ 256*densityOf V := by
  have hf x y := (hg.estimate x y).2
  simp only [Matrix.add_apply] at hf
  have he := test_large hm hg
  rw [score_sum] at he
  have ht := score_cheap hm hl (fun x y => by linarith only [hv x y,hf x y]) hs hu
  have hq := quad_bound (V := V) hm (fun x y => by linarith only [hl x y,hf x y])
  have hw := score_trade hv (16*m)
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [← baseMass_eq hm,Nat.cast_pow]
  linarith only [hw,hq,mul_le_mul_of_nonneg_left he hp.le,mul_le_mul_of_nonneg_left ht hp.le]

end LogRank.Saddle

module

public import LogRank.MotionResidue

/-! Average squared Frobenius loss for an arbitrary restriction of the column orbit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

theorem discard_estimate [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hr : Retains χ F p H K) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card) :
    avg univ (fun x => squareSize (error H K B F x)) ≤
      ((1:ℝ)/2)^(2*p) * (2^n:ℕ) := by
  have he := sum_le_sum (s := univ) fun i _ => cut_price hG hχ hr B i
  rw [← Finset.mul_sum,← Finset.mul_sum,total hχ] at he
  have hh := mul_le_mul_of_nonneg_right he (card_real hb).le
  rw [mul_assoc ((Fintype.card G:ℝ)^2),indicator hχ hb] at hh
  have hpos := card_real hb
  have hp : (0:ℝ) < Fintype.card G := by positivity
  have hi : (0:ℝ) < Fintype.card I := by positivity
  have hx : (Fintype.card G:ℝ) ≤ ((2^n:ℕ):ℝ) * B.card := by exact_mod_cast hn
  rw [avg,card_univ,div_le_iff₀ hp,div_pow,one_pow,div_mul_eq_mul_div,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _
    (by positivity : (0:ℝ) < (Fintype.card I:ℝ) * B.card)
  have hz := mul_le_mul_of_nonneg_left hx (mul_pos hp hi).le
  linarith only [hh,hz]

theorem read_discard [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hr : Retains χ F p H K) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hs : S.Nonempty) (hd : Fintype.card G ≤ t * S.card)
    (ht : 4096 * t * 2^n ≤ 2^(2*p)) (hv : ∀ y ∈ S, en (v y) ≤ 1) (a : G) :
    read S v (smooth (points H) (smooth B F)) a ≤
      read S v (smooth (points K) (smooth B F)) a + 1/64 := by
  let R := error H K B F
  let g (y : G) := response (R (y+a)) (v y)
  have he (y : G) (hy : y ∈ S) : (g y)^2 ≤ squareSize (R (y+a)) :=
    (response_sq (hv y hy)).trans (size_test _ (hv y hy))
  have hh := avg_part hs hd (f := fun y => squareSize (R (y+a))) (fun _ => size_nn _)
  rw [avg_move a (fun y => squareSize (R y))] at hh
  have ha := (avg_square hs g).trans ((avg_mono he).trans
    (hh.trans ((mul_le_mul_of_nonneg_left (discard_estimate hG hχ hr hb hn) (Nat.cast_nonneg t)).trans
      (charge_small ht))))
  have hu : avg S g ≤ (1:ℝ)/64 :=
    le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ha
  rw [Periods.read,Periods.read,← sub_le_iff_le_add',← avg_sub]
  simpa only [g,R,error,response_sub] using hu

end LogRank.Motion

module

public import LogRank.PrecisionCosts
public import LogRank.PrecisionLetters

/-! Each final mark set retains the necessary mass in its own row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Precision

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype Y] [Nonempty Y]

theorem marks {U : X → Finset Y} (h : Settings p s B k c)
    (hj : j ≤ 5809*p) (ht : Ribbon.Counts (B^346) (2*k*j) (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(B^45328)*(U i).card := by
  have hx := (ht i).2.2
  rw [card_univ] at hx
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (calls h (hj.trans (Nat.mul_le_mul_right p (by decide : 5809 ≤ 8001)))))
    (by positivity : 0 ≤ ((↑(B^346):ℝ))^131)
  have hh := hx.trans he
  rw [Nat.cast_pow,← pow_mul,← pow_succ'] at hh
  have hb := h.toParameters.lo
  have hc := hh.trans (Rounds.budget_log hb (by decide : 346*131+1+1 ≤ 45328))
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hc
  exact_mod_cast hc

theorem charges (hb : 2^40 ≤ B) :
    Beacon.rows (B^3) (B^22) (B^39452) (B^5827) (B^45328) ≤ B^45332 ∧
    Beacon.cols (B^3) (B^45328) ≤ B^45332 :=
  charge_bound (e := 39452) (l := 5827) (u := 45328) (n := 45328)
    hb (by decide) (by decide)

end LogRank.Precision

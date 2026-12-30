module

public import LogRank.PrecisionCosts
public import LogRank.ThinRunLetters

/-! Selection and radius charges at the lower observation scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ArcRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000



variable [Fintype Y] [Nonempty Y]

theorem marks {U : X → Finset Y} (h : Settings p s B k c)
    (hj : j ≤ 7956*p) (ht : Ribbon.Counts (B^186) (2*k*j) (fun _ => univ) U) (i : X) :
    Fintype.card Y ≤ 2^(B^24368)*(U i).card := by
  have hx := (ht i).2.2
  rw [card_univ] at hx
  have he := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (calls h (hj.trans (Nat.mul_le_mul_right p (by decide : 7956 ≤ 8001)))))
    (by positivity : 0 ≤ ((↑(B^186):ℝ))^131)
  have hh := hx.trans he
  rw [Nat.cast_pow,← pow_mul,← pow_succ'] at hh
  have hb := h.toParameters.lo
  have hc := hh.trans (Rounds.budget_log hb (by decide : 186*131+1+1 ≤ 24368))
  have hp : 0 < ((U i).card:ℝ) := by exact_mod_cast (ht.pos i).card_pos
  rw [log_le_log_iff (by positivity) (by positivity),div_le_iff₀ hp] at hc
  exact_mod_cast hc

theorem charges (hb : 2^40 ≤ B) :
    Beacon.rows (B^3) (B^22) (B^24332) (B^6) (B^24368) ≤ B^24372 ∧
    Beacon.cols (B^3) (B^24368) ≤ B^24372 :=
  Precision.charge_bound (e := 24332) (l := 6) (u := 24368) (n := 24368)
    hb (by decide) (by decide)

end LogRank.ArcRun

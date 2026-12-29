module

public import LogRank.JointPickTrack

/-! Use the fraction of disagreements with a fixed bit. Both colors and both orientations are available. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

def hit (f : X → Y → Bool) (w : Bool) (x : X) (y : Y) : ℝ :=
  if f x y = w then 0 else 1

def deg (f : X → Y → Bool) (w : Bool) (T : Finset Y) (x : X) :=
  avg T (hit f w x)

def rate (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y) :=
  avg S (deg f w T)

theorem hit_nn (f : X → Y → Bool) (w : Bool) (x : X) (y : Y) :
    0 ≤ hit f w x y := by unfold hit; split <;> norm_num

theorem hit_le (f : X → Y → Bool) (w : Bool) (x : X) (y : Y) :
    hit f w x y ≤ 1 := by unfold hit; split <;> norm_num

theorem deg_nn (f : X → Y → Bool) (w : Bool) (T : Finset Y) (x : X) :
    0 ≤ deg f w T x := avg_nonneg fun _ _ => hit_nn _ _ _ _

theorem rate_nn (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y) :
    0 ≤ rate f w S T := avg_nonneg fun _ _ => deg_nn _ _ _ _

theorem rate_le (f : X → Y → Bool) (w : Bool) (hs : S.Nonempty) (ht : T.Nonempty) :
    rate f w S T ≤ 1 :=
  avg_le hs fun _ _ => avg_le ht fun _ _ => hit_le _ _ _ _

theorem reverse (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y) :
    rate (Function.swap f) w T S = rate f w S T := (avg_comm S T (hit f w)).symm

theorem both (f : X → Y → Bool) (w : Bool) (hs : S.Nonempty) (ht : T.Nonempty) :
    rate f w S T + rate f (!w) S T = 1 := by
  unfold rate deg
  rw [← avg_add]
  simp only [← avg_add]
  apply (avg_congr _).trans (avg_const hs 1)
  intro x _
  apply (avg_congr _).trans (avg_const ht 1)
  intro y _
  cases h : f x y <;> cases w <;> simp [hit,h]

theorem numerator (f : X → Y → Bool) (w : Bool) (S : Finset X) (T : Finset Y) :
    rate f w S T = (Positive.misses f S T w : ℝ) / ((S.card:ℝ)*T.card) := by
  rw [Positive.miss_total]
  simp only [rate,deg,hit,Moment.avg,← Finset.sum_div]
  ring

theorem rate_lower {a : ℕ} (ha : 0 < a) (hs : S.Nonempty) (ht : T.Nonempty)
    (h : S.card*T.card ≤ a*Positive.misses f S T w) :
    (a:ℝ)⁻¹ ≤ rate f w S T := by
  rw [numerator,le_div_iff₀ (mul_pos (card_real hs) (card_real ht)),
    inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h

end LogRank.JointPick

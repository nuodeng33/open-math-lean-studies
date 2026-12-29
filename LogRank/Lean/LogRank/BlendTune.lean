module

public import LogRank.BlendCapacity

/-! Choose a rank exponent and an iteration count from the two independent logarithms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


open Real

def logWeight (G : ℝ) := 1+log G
def rate (J G : ℝ) := √J + √(G*logWeight G)
def steps (M E : ℝ) := ⌊E/M⌋₊ + 1

variable {M E J F : ℝ}

theorem steps_pos (M E : ℝ) : 1 ≤ steps M E := Nat.succ_pos _

theorem lower (hM : 0 < M) (E : ℝ) : E ≤ (steps M E:ℝ)*M := by
  rw [← div_le_iff₀ hM,steps,Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

theorem upper (hM : 0 < M) (hE : 0 ≤ E) :
    (steps M E:ℝ) ≤ E/M+1 := by
  rw [steps,Nat.cast_succ]
  exact add_le_add (Nat.floor_le (div_nonneg hE hM.le)) le_rfl

theorem step_bound (hM : 1 ≤ M) (hE : 0 ≤ E) (he : E ≤ M^2) :
    (steps M E:ℝ) ≤ 2*M := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hx : E/M ≤ M := (div_le_iff₀ hm).mpr (by rwa [← sq])
  exact (upper hm hE).trans (by linarith)

theorem unit_bounds (h : 1 ≤ F) : 1 ≤ logWeight F ∧ logWeight F ≤ F := by
  have hh := log_nonneg h
  have hu := log_le_sub_one_of_pos (zero_lt_one.trans_le h)
  unfold logWeight
  constructor <;> linarith

theorem rate_bound (hJ : 1 ≤ J) (hF : 1 ≤ F) :
    1 ≤ rate J F ∧ J ≤ rate J F ^ 2 ∧ F*logWeight F ≤ rate J F ^ 2 := by
  have hz := (unit_bounds hF).1
  have hj : 0 ≤ J := zero_le_one.trans hJ
  have hf : 0 ≤ F*logWeight F := mul_nonneg (zero_le_one.trans hF) (zero_le_one.trans hz)
  have hx : 1 ≤ √J := by simpa using sqrt_le_sqrt hJ
  unfold rate
  exact ⟨hx.trans (le_add_of_nonneg_right (by positivity)),
    (sq_sqrt hj).symm.trans_le (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity)) _),
    (sq_sqrt hf).symm.trans_le (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_left (by positivity)) _)⟩

end LogRank.Blend

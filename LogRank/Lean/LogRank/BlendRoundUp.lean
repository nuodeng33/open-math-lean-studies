module

public import LogRank.BlendTune

/-! Round the exponential base once while preserving both price comparisons. -/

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
variable {M : ℝ}

theorem rounded (hm : 1 ≤ M) (hk : 1 ≤ k) (he : (k:ℝ) ≤ 2*M) :
    ∃ v : ℕ, 0 < v ∧ 400000*M ≤ log ((v:ℝ)^k) ∧ log ((v:ℝ)^k) ≤ 400002*M := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hM : 0 < M := zero_lt_one.trans_le hm
  let x := 400000*M/(k:ℝ)
  let v := ⌈exp x⌉₊
  have hh : 1 ≤ exp x := Real.one_le_exp (by unfold x;positivity)
  have hl : exp x ≤ (v:ℝ) := Nat.le_ceil _
  have hu : (v:ℝ) < exp x+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hv : (0:ℝ) < v := (exp_pos _).trans_le hl
  have hx : (k:ℝ)*x=400000*M := mul_div_cancel₀ _ hp.ne'
  refine ⟨v,by exact_mod_cast hv,?_,?_⟩
  · have h := log_le_log (exp_pos x) hl
    rw [log_exp] at h
    rw [log_pow]
    exact hx.symm.trans_le (mul_le_mul_of_nonneg_left h hp.le)
  have ht : (v:ℝ) ≤ exp (x+1) := by
    rw [exp_add]
    have hs := add_one_le_exp (1:ℝ)
    nlinarith only [hu,hh,mul_le_mul_of_nonneg_left hs (exp_pos x).le]
  have hd := log_le_log hv ht
  rw [log_exp] at hd
  rw [log_pow]
  linarith only [mul_le_mul_of_nonneg_left hd hp.le,he,hx]

end LogRank.Blend

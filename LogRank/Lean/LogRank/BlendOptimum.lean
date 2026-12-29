module

public import LogRank.BlendReal
public import LogRank.BlendFixed

/-! A deterministic upper bound for every exact Euclidean factorization and both real input alphabets. -/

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
variable {M F J A : ℝ}

theorem parameters (ha : 1 ≤ A) (r : ℕ) :
    ∃ p k v b, Room p k v b ∧ r+1 ≤ b^p ∧ A ≤ (b:ℝ)^k ∧
      log (b:ℝ) ≤ 400002*rate (1+log ((r:ℝ)+1)) (1+log A) := by
  let J := 1+log ((r:ℝ)+1)
  let F := 1+log A
  let M := rate J F
  let k := steps M F
  let p := steps M J
  have hj : 1 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  have hf : 1 ≤ F := le_add_of_nonneg_right (log_nonneg ha)
  obtain ⟨hm,hs,ht⟩ := rate_bound hj hf
  have hf' : F ≤ M^2 :=
    (le_mul_of_one_le_right (zero_le_one.trans hf) (unit_bounds hf).1).trans ht
  obtain ⟨v,hv,hl,hu⟩ := rounded hm (steps_pos M F) (step_bound hm (zero_le_one.trans hf) hf')
  have h₀ := enough hm hj hf hs ht hv hl
  have hp := pow_pos hv k
  have h₁ : 400000*M ≤ log ((v^k:ℕ):ℝ) := by rw [Nat.cast_pow];exact hl
  have hr := below hm hp h₁ (show 0 < (r:ℝ)+1 by positivity)
  refine ⟨p,k,v,v^k,h₀,?_,below hm hp h₁ (zero_lt_one.trans_le ha),?_⟩
  · change (r:ℝ)+1 ≤ ((v^k:ℕ):ℝ)^p at hr
    exact_mod_cast hr
  rw [Nat.cast_pow]
  exact hu

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem Price.uniform (ha : 1 ≤ A) (hf : Price (Paths.signed g) A) :
    (detCommComplexity g:ℝ) ≤
      exp (3400017000 * rate (1+log (((commMatrix g).rank:ℝ)+1)) (1+log A)) := by
  obtain ⟨p,k,v,b,h,hr,he,hh⟩ := parameters ha (commMatrix g).rank
  have hp := h.support.big
  have hb : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc := (h.protocol hr (zero_le_one.trans ha) he hf).cost_le
  apply (show (detCommComplexity g:ℝ) ≤ (b:ℝ)^8500 by exact_mod_cast hc).trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow,Nat.cast_ofNat]
  linarith only [hh]

end LogRank.Blend

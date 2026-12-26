module

public import RankCompetition.NR01.RefinedGuard
public import RankCompetition.NR01.RefinedGap

/-!
The leading constant in the refined rectangle covering number
is one in base two. The additive overhead is bounded explicitly.
Every cover index is counted, including the final pair.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

namespace Guard

theorem square (k : ℕ) :
    (5*k+9)*(5*k+9+1) ≤ 2^(k+7) := by
  by_cases h : k = 0
  · subst k;decide
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases hk : k = 0
    · subst k;decide
    have he := ih hk
    rw [show k+1+7=k+7+1 by omega,pow_succ]
    have hh : k ≤ k^2 := by nlinarith
    ring_nf at he ⊢
    omega

theorem size_control (t : ℕ) :
    count t ≤ 4*(t+1)^4 := by unfold count;ring_nf;omega

theorem number (h : t+1 ≤ 2^k) :
    (5*k+9)*count t ≤ (5*k+9).choose ((5*k+9)/2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 5*k+9+1 by omega)
  rw [← mul_assoc,mul_comm (5*k+9+1)]
  refine le_trans ?_ (central (5*k+9))
  have hc : count t ≤ 4 * (2^k)^4 :=
    (size_control t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  refine (Nat.mul_le_mul (square k) hc).trans ?_
  rw [← pow_mul,show 4 * 2^(k*4) = 2^(2+k*4) by rw [pow_add]; rfl,← pow_add]
  exact le_of_eq (congrArg (fun u : ℕ => 2^u) (by omega))

theorem affine (hn : 3 ≤ n) (ht : n ≤ 2^t) (hk : t+1 ≤ 2^k) :
    rrcb (slack n) ≤ t + 10*k + 20 := by
  have h := cost hn ht (by omega : 0 < 5*k+9) (number hk)
  omega

theorem tail {t : ℕ} (ht : 260 ≤ t) :
    7*(t + 10*Nat.clog 2 (t+1)+20) ≤ 10*(t-1) := by
  let l := Nat.clog 2 (t+1)
  change 7*(t+10*l+20) ≤ _
  by_cases h : l ≤ 9
  · omega
  have hw : 2^(l-1) ≤ t := Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < t+1))
  have he (k : ℕ) (hk : 9 ≤ k) : 70*(k+1)+150 ≤ 3*2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  have hp := he (l-1) (by omega)
  omega

end Guard

theorem sharp_scale (hn : 3 ≤ n) :
    Nat.clog 2 n ≤ rrcb (slack n) ∧
    rrcb (slack n) ≤ Nat.clog 2 n + 10*Nat.clog 2 (Nat.clog 2 n + 1) + 20 :=
  ⟨lower hn, Guard.affine hn (Nat.le_pow_clog (by decide) _)
    (Nat.le_pow_clog (by decide) _)⟩

set_option exponentiation.threshold 300 in
theorem wide_gap (hn : 2^259 < n) (hf : Factors (slack n) r) :
    rrcb (slack n) < r := by
  have hb : 3 ≤ n := by omega
  have he : 260 ≤ Nat.clog 2 n := by
    by_contra! h
    exact hn.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega))
  have h₀ := (sharp_scale hb).2
  have h₁ := Guard.tail he
  have h₂ := ordinary_lower hb hf
  omega

end RankCompetition.NR01.Refined

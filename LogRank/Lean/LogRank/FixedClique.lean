module

public import LogRank.CliqueWindow

/-! A sufficient condition involving one fixed forbidden clique at
a time. This is an implication only. The reverse implication is
not needed by the common-clique criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {q d a p : ℕ}

def FixedClique : Prop :=
  ∃ a k d₀ : ℕ, 0 < a ∧ ∀ d, d₀ ≤ d → Often d (a*height d^k)

omit [Nonempty X] [Nonempty Y] in
theorem fixed_cost {d₀ : ℕ} (ha : 0 < a)
    (h : ∀ d, d₀ ≤ d → Often d (a*height d^k)) (f : X → Y → Bool) :
    Computes f ((d₀+16*priceFactor a k+9)*height (bitMatrix f).rank^(k+2)) := by
  let r := (bitMatrix f).rank
  by_cases hr : 0 < r ∧ priceFactor a k ≤ r ∧ d₀ ≤ r
  · have hp := h _ (hr.2.2.trans (window_large ha k r))
    apply (protocol_of_often ha hr.1 hr.2.1 hp X Y f le_rfl).weaken
    exact Nat.mul_le_mul_right _ (by omega)
  apply (computes_rank_succ f).weaken
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (height_pos r) _))
  change r+1 ≤ d₀ + 16 * priceFactor a k + 9
  omega

theorem FixedClique.claim (e : FixedClique) : Claim := by
  obtain ⟨a,k,d₀,ha,h⟩ := e
  exact claim_iff_polyCost.mpr ⟨d₀+16*priceFactor a k+9,k+2,
    fun _ _ _ _ f => fixed_cost ha h f⟩

theorem failure_fixed (h : ¬ Claim) (ha : 0 < a) (k d₀ : ℕ) :
    ∃ d ≥ d₀, ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
        (bitMatrix g).rank^(a*height d^k) ≤ N ∧ ¬ Clique g d := by
  have he : ¬ ∀ d, d₀ ≤ d → Often d (a*height d^k) :=
    fun hc => h (FixedClique.claim ⟨a,k,d₀,ha,hc⟩)
  unfold Often Exponent at he
  push Not at he
  exact he

end LogRank.Grid

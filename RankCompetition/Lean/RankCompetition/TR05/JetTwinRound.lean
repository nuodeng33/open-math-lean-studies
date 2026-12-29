module

public import RankCompetition.TR05.JetCircuitRoutes
public import Mathlib.Tactic.Linarith

/-!
The product of factors already added pays for trimming the next grid.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

variable {P M D k w h u : ℕ}

/-- The same rounding allowance can be used at every intermediate size. -/
theorem ceiling (hp : 0 < P) (hm : P ≤ M) (hd : 0 < D)
    (h₀ : P*(P+w*k) ≤ w*M) (h₁ : w ≤ D*u) (h₂ : h+u=P) :
    2 ≤ D*M/P+1 ∧ (D*M/P+1)*h+D*k ≤ D*M := by
  have hr : P*k ≤ M := by
    have hw : 0 < w := by
      by_contra! hw
      rw [show w=0 by omega,zero_mul,add_zero,zero_mul] at h₀
      have := Nat.mul_pos hp hp
      omega
    apply Nat.le_of_mul_le_mul_left _ hw
    nlinarith only [h₀,Nat.zero_le (P*P)]
  have hs : P*P ≤ (D*u)*(M-P*k) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ h₁)
    rw [Nat.mul_sub]
    have he : P*P+w*(P*k) ≤ w*M := by nlinarith only [h₀]
    omega
  have hc : 1 ≤ D*M/P := by
    rw [Nat.le_div_iff_mul_le hp,one_mul]
    exact hm.trans ((one_mul M).ge.trans (Nat.mul_le_mul_right M hd))
  have hu : h ≤ P := by omega
  have hl : P*(h+D*k) ≤ (D*M)*u := by
    have hi := Nat.mul_le_mul_left (D*(P*k)) (show 1 ≤ u by
      by_contra! ht;rw [show u=0 by omega,mul_zero,zero_mul] at hs;have := Nat.mul_pos hp hp;omega)
    nlinarith only [hi,hs,congrArg (fun x => D*u*x) (Nat.sub_add_cancel hr),
      Nat.mul_le_mul_left P hu]
  refine ⟨by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hp
  have he := Nat.mul_le_mul_right h (Nat.mul_div_le (D*M) P)
  nlinarith only [hl,he,congrArg (fun z => z*(D*M)) h₂]

theorem base_cost (hh : 0 < h) (hp : 0 < P) (hm : P ≤ M)
    (h₀ : P*(P+w*k) ≤ w*M) (h₁ : w ≤ u) (h₂ : h+u=P) :
    2 ≤ M/P+1 ∧ M/P+1 ≤ M/h := by
  have he := ceiling hp hm (D:=1) (by decide) h₀ (by omega) h₂
  rw [one_mul,one_mul] at he
  exact ⟨he.1,(Nat.le_div_iff_mul_le hh).mpr (by omega)⟩

end RankCompetition.TR05.Jet.Twin

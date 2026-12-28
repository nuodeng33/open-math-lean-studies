module

public import LogRank.LiftMomentCost

/-! A normalized central moment with small projected Hankel error on the scaled vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet Matrix Square Compression LiftMoment

variable {I : Type} [DecidableEq I] [Fintype I] {b D : ℕ} {τ ξ : ℝ}

private theorem sample_bound (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1)
    {M : ℝ} (hM : 0 < M) (l : List (Key I b)) (r : ℕ) (hr : r + 1 ≤ l.length) :
    |alt (fun U : Finset I => ξ • liftPoint b (nodes I τ U)) l /
      (M * ξ * τ ^ Fintype.card I)| ≤ ξ ^ r / M := by
  rw [abs_div, abs_of_pos (by positivity : 0 < M * ξ * τ ^ Fintype.card I),
    div_le_div_iff₀ (by positivity) hM]
  have h := pow_le_pow_of_le_one hξ.le hξ' hr
  rw [pow_succ] at h
  calc
    _ ≤ (ξ ^ r * ξ * τ ^ Fintype.card I) * M :=
      mul_le_mul_of_nonneg_right ((alt_bound hξ ht ht' l).trans
        (mul_le_mul_of_nonneg_right h (by positivity))) hM.le
    _ = _ := by ring

theorem lift_moment [Nonempty I] (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    let x := fun U : Finset I => ξ • liftPoint b (nodes I τ U)
    ∃ v : Key (Key I b) D → ℝ, en v ≤ 1 ∧ central v ∧
      Cost (hankel v - Jet.F x ∅ * hankel v) ((ξ ^ D) ^ 2) ∧
      ∀ {a : ℝ} (p : Key (Key I b) D → ℝ),
        (∀ U : Finset I, Jet.eval (x U) ⬝ᵥ p = a * ∏ i : I, nodes I τ U i) →
        p ⬝ᵥ v = a / ((Fintype.card (Key (Key I b) D) : ℝ) * ξ) := by
  let x := fun U : Finset I => ξ • liftPoint b (nodes I τ U)
  let M := (Fintype.card (Key (Key I b) D) : ℝ)
  let q := M * ξ * τ ^ Fintype.card I
  have hM : 0 < M := key_size (Key I b) D
  have hM₁ : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card (Key (Key I b) D) from
      Fintype.card_pos_iff.mpr ⟨Jet.empty (Key I b) D⟩)
  refine ⟨sample x q, ?_, sample_central x q, ?_, ?_⟩
  · rw [en_sum]
    calc
      _ ≤ ∑ _w : Key (Key I b) D, (1 / M) ^ 2 := by
        refine sum_le_sum fun w _ => ?_
        by_cases hw : w.val.length = 0
        · rw [sample, List.length_eq_zero_iff.mp hw, alt_nil, zero_div,
            zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hw' := sample_bound hξ hξ' ht ht' hM w.val 0 (by omega)
        rw [pow_zero] at hw'
        exact hw'
      _ = 1 / M := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        change M * (1 / M) ^ 2 = 1 / M
        field_simp
      _ ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hM₁
  · apply sample_cost (show x ∅ = 0 by simp [x]) q (by positivity)
    exact fun l hl => sample_bound hξ hξ' ht ht' hM l D hl
  intro a p hp
  rw [sample_pair x q p hp]
  change a * τ ^ Fintype.card I / (M * ξ * τ ^ Fintype.card I) = a / (M * ξ)
  field_simp

end LogRank.NilTest

module

public import LogRank.VineyardCloud

/-! Average and preassigned-direction estimates on any set above the deletion threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S T : Finset X}

private theorem unit_local (h : Cloud z D r θ) (v : I → ℝ) (hv : en v ≤ 1)
    (hk : (Fintype.card X:ℝ) ≤ 8*r*T.card) :
    ∑ x ∈ T, (z x ⬝ᵥ v)^2 ≤ 9/8 * θ^4 * T.card := by
  have hcount : ((T.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ θ^4 * T.card / 8 := by
    have hr := h.pos
    calc
      _ ≤ ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ T))
      _ ≤ _ := (h.angle v hv).trans ((mul_le_mul
        (allow_le h.pos h.theta h.small (by omega : 4 ≤ 4*D+4)) hk (by positivity)
        (by positivity)).trans_eq (by field_simp; ring))
  calc
    _ ≤ ∑ x ∈ T, (θ^4 + if θ^2 < |z x ⬝ᵥ v| then (1:ℝ) else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · exact le_add_of_nonneg_of_le (by positivity) ((Angle.cs _ _).trans
          ((mul_le_of_le_one_left (en_nn v) (h.unit x)).trans hv))
      · rename_i hl
        rw [add_zero,← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hl) 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      linarith only [hcount]

theorem Cloud.linear (h : Cloud z D r θ)
    (hk : (Fintype.card X:ℝ) ≤ 8*r*T.card) (a : I → ℝ) :
    ∑ x ∈ T, (z x ⬝ᵥ a)^2 ≤ 9/8 * θ^4 * T.card * en a := by
  rcases (en_nn a).eq_or_lt with he | he
  · rw [← he,mul_zero]
    exact sum_nonpos fun x _ => (Angle.cs _ _).trans (by change en (z x) * en a ≤ _; rw [← he,mul_zero])
  have ha := Real.sq_sqrt he.le
  have hu : en ((√(en a))⁻¹ • a) ≤ 1 := by
    rw [Square.en_factor,inv_pow,ha,inv_mul_cancel₀ he.ne']
  have hh := unit_local h _ hu hk
  simp only [dotProduct_smul,smul_eq_mul,mul_pow,inv_pow,ha,← Finset.mul_sum] at hh
  exact (inv_mul_le_iff₀ he).mp hh |>.trans_eq (mul_comm _ _)

theorem Cloud.adaptive (h : Cloud z D r θ)
    (hk : (Fintype.card X:ℝ) ≤ 8*r*T.card) {B : Fin D → X → J → ℝ}
    (hb : ∀ n x, en (B n x) ≤ 1) (u : Joint I J D → ℝ) :
    ∑ x ∈ T, ((tensor D θ z B *ᵥ u) x)^2 ≤ (9/8:ℝ)*θ^2*T.card * en u :=
  local_tensor T u hk h.pos h.theta h.small
    (allow_le h.pos h.theta h.small (by omega)) h.unit hb h.angle

end LogRank.Vineyard

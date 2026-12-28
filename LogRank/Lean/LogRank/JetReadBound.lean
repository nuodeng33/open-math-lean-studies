module

public import LogRank.JetFresh

/-! Distinct probe indices and old words read disjoint enlarged coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

theorem read_bound (w : Key (W Z d) d → ℝ) :
    ∑ p, read w p ⬝ᵥ read w p ≤ w ⬝ᵥ w := by
  classical
  let s := (univ : Finset (Slot Z d)).filter short
  have hi : Set.InjOn fresh (s : Set (Slot Z d)) := by
    intro t ht u hu he
    exact fresh_inj t u (mem_filter.mp ht).2 (mem_filter.mp hu).2 he
  have he : (∑ p, read w p ⬝ᵥ read w p) =
      ∑ t ∈ s, w (fresh t) * w (fresh t) := by
    unfold s
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [dotProduct]
    refine sum_congr rfl fun t _ => ?_
    unfold short read
    split <;> simp_all only [zero_mul]
  rw [he,dotProduct]
  have hh := sum_le_sum_of_subset_of_nonneg
    (f := fun a => w a * w a) (subset_univ (s.image fresh))
    (fun _ _ _ => mul_self_nonneg _)
  rwa [sum_image hi] at hh

def bill (S : ℝ) (w : Key (W Z d) d → ℝ) (p : Key Z d) :=
  (cut Z d)ᵀ *ᵥ ((-S⁻¹) • read w p)

theorem bill_bound (S : ℝ) (w : Key (W Z d) d → ℝ) :
    ∑ p, bill S w p ⬝ᵥ bill S w p ≤ (4:ℝ)^d / S^2 * (w ⬝ᵥ w) := by
  have hp (p : Key Z d) : bill S w p ⬝ᵥ bill S w p ≤
      (4:ℝ)^d / S^2 * (read w p ⬝ᵥ read w p) := by
    change test _ _ ≤ _
    rw [test_mul,neg_sq,inv_pow]
    refine (mul_le_mul_of_nonneg_left (cut_transpose_bound _) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv,mul_comm ((S^2)⁻¹),mul_assoc,mul_comm _ ((S^2)⁻¹),mul_assoc]
  refine (sum_le_sum (s := univ) fun p _ => hp p).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (read_bound _) (by positivity)

end LogRank.Jet

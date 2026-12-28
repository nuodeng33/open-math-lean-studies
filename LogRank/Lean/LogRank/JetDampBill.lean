module

public import LogRank.JetDampEval
public import LogRank.JetDampCut
public import LogRank.JetDisjoint

/-! Scaling the old letters by two allows the probe discrepancy to be charged
after damping, with no dependence on the maximum degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} [Fintype Z] {d : ℕ}

theorem damp_bill_bound (S : ℝ) (w : Key (W Z d) d → ℝ) :
    ∑ p, test (damp Z d 2) (bill S w p) ≤ (S^2)⁻¹ * (w ⬝ᵥ w) := by
  have hp (p : Key Z d) : test (damp Z d 2) (bill S w p) ≤
      (S^2)⁻¹ * (read w p ⬝ᵥ read w p) := by
    have he : test (damp Z d 2) (bill S w p) =
        test (damp Z d 2 * (cut Z d)ᵀ) ((-S⁻¹) • read w p) := by
      rw [test,test,bill,mulVec_mulVec]
    rw [he,test_mul,neg_sq,inv_pow]
    exact mul_le_mul_of_nonneg_left (damp_cut_contractive Z d _) (by positivity)
  apply (sum_le_sum (s := univ) fun p _ => hp p).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (read_bound _) (by positivity)

theorem damp_bill_loss (S : ℝ) (u : Key (W Z d) d → ℝ) :
    ∑ p, test (damp Z d 2) (bill S u p) ≤
      (S^2)⁻¹ * (u ⬝ᵥ u - test (J Z d)ᵀ u) := by
  simpa only [bill_sub_J,J_loss] using damp_bill_bound S (u - J Z d *ᵥ (J Z d)ᵀ *ᵥ u)

variable {X : Type} (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem damp_append_residual (hS : 0 < S) (w : Key (W Z d) d → ℝ) (p : Key Z d) :
    let z' := (2:ℝ) • z
    let v := damp Z d 2 *ᵥ mix ((h z' R x).col p) ((B z' R S x)ᵀ *ᵥ w)
    let u := damp Z d 2 *ᵥ bill S (E (widen z' R S) x *ᵥ w) p
    v - E z x *ᵥ v = u - E z x *ᵥ u := by
  dsimp only
  rw [B_trans]
  apply residual_eq z x
  rw [← mulVec_sub]
  exact damp_space z x (by norm_num) (bill_error _ _ _ hS _ (E_mem _ _ _))

theorem damp_append_probe_loss (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    let z' := (2:ℝ) • z
    (∑ p, let v := damp Z d 2 *ᵥ mix ((h z' R x).col p) ((B z' R S x)ᵀ *ᵥ w)
          (v - E z x *ᵥ v) ⬝ᵥ (v - E z x *ᵥ v)) ≤
      (S^2)⁻¹ * (w ⬝ᵥ w - test (B z' R S x)ᵀ w) := by
  dsimp only
  refine le_trans ?_ ((damp_bill_loss S (E (widen ((2:ℝ) • z) R S) x *ᵥ w)).trans ?_)
  · refine sum_le_sum fun p _ => ?_
    have he := damp_append_residual z R x hS w p
    dsimp only at he
    rw [he]
    exact proj_residual (E_symm _ _) (E_idem _ _) _
  simp only [test,B_trans]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (E_contractive _ _ _) le_rfl) (by positivity)

end LogRank.Jet

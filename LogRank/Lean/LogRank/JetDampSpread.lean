module

public import LogRank.JetDampCut
public import LogRank.JetAdvCost

/-! The damped split of a coefficient array is contractive in Frobenius norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z I : Type} [Fintype Z] {d : ℕ}

theorem spread_mass_eq_cut [Fintype I] (P : Matrix (Key Z d) I ℝ) :
    Angle.mass (spread P) = Angle.mass (cut Z d * P) := by
  simp only [Angle.mass_sum,Fintype.sum_prod_type,spread_apply]
  rw [sum_comm]

theorem damp_spread_mass [Fintype I] (P : Matrix (Key Z d) I ℝ) :
    Angle.mass (spread (damp Z d 2 * P)) ≤ Angle.mass P := by
  rw [spread_mass_eq_cut,← Matrix.mul_assoc]
  exact adv_mass_left (cut_damp_contractive Z d) P

theorem damp_mix (c : ℝ) (u v : Key Z d → ℝ) :
    damp Z d c *ᵥ mix u v = mix (damp Z d c *ᵥ u) (damp Z d c *ᵥ v) := by
  funext w
  rw [damp_apply]
  change (c^w.val.length)⁻¹ * (∑ p, cut Z d p w * (u p.1 * v p.2)) =
    ∑ p, cut Z d p w * ((damp Z d c *ᵥ u) p.1 * (damp Z d c *ᵥ v) p.2)
  rw [Finset.mul_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a.val.length+b.val.length = w.val.length
  · change (c^w.val.length)⁻¹ * (cut Z d (a,b) w * (u a * v b)) =
      cut Z d (a,b) w * ((damp Z d c *ᵥ u) a * (damp Z d c *ᵥ v) b)
    rw [damp_apply,damp_apply,← h,pow_add,mul_inv]
    ring
  rw [cut_length _ _ _ h,zero_mul,zero_mul,mul_zero]

end LogRank.Jet

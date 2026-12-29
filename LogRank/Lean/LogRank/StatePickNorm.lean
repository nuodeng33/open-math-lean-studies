module

public import LogRank.StatePickRule

/-! Normalize a rectangular test by the square root of its number of rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X}

def batch (A : Matrix X Z ℝ) := (√(Fintype.card X:ℝ))⁻¹ • A

omit [Fintype X] [Fintype Z] in
theorem batch_rows (z : Matrix X Z ℝ) (S : Finset X) :
    batch (rows z S) = cloud z S := by simp only [batch,Fintype.card_coe,cloud]

theorem uniform_mass {A : Matrix X Z ℝ} (ht : 0 ≤ t) (ha : ∀ i, A i ⬝ᵥ A i ≤ t) :
    mass (batch A) ≤ t := by
  by_cases he : 0 < Fintype.card X
  · have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast he
    have hv : (∑ i, ∑ j, (A i j)^2) ≤ Fintype.card X * t := by
      simpa only [dotProduct,sq,sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => ha i)
    simp only [batch,mass_sum,Matrix.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
      inv_pow,sq_sqrt hp.le]
    exact (inv_mul_le_iff₀ hp).mpr hv
  have h₀ : Fintype.card X = 0 := by omega
  simp [batch,h₀,mass,ht]

theorem uniform_hit [Nonempty X] {A B : Matrix X Z ℝ}
    (ha : ∀ i, 3/4 ≤ A i ⬝ᵥ B i) :
    3/4 ≤ nuclear (batch A*(batch B)ᵀ) := by
  apply le_trans _ (nuclear_trace _)
  have hp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : (Fintype.card X:ℝ)*(3/4) ≤ (A*Bᵀ).trace := by
    simpa only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,dotProduct,
      sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => ha i)
  rw [batch,batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    inv_pow,sq_sqrt hp.le,trace_smul,smul_eq_mul,le_inv_mul_iff₀ hp]
  exact hh

theorem light_pair {A : Matrix X Z ℝ} {B : Matrix Y Z ℝ} (ht : 0 ≤ t)
    (ha : ∀ i, A i ⬝ᵥ A i ≤ t) (hb : ∀ i, t*(B i ⬝ᵥ B i) ≤ 1/16) :
    nuclear (batch A*(batch B)ᵀ) ≤ 1/4 := by
  apply le_of_sq_le_sq _ (by norm_num)
  apply ((nuclear_charge _ _).trans _)
  rw [mass_trans]
  rcases ht.eq_or_lt with hh|hh
  · linarith only [mul_le_mul_of_nonneg_right ((uniform_mass ht ha).trans hh.ge)
      (mass_nn (batch B))]
  have hv : ∀ i, B i ⬝ᵥ B i ≤ (1/16)/t := fun i =>
    (le_div_iff₀ hh).mpr (by rw [mul_comm];exact hb i)
  have hm := mul_le_mul (uniform_mass ht ha) (uniform_mass (by positivity) hv) (mass_nn _) ht
  rw [mul_div_cancel₀ _ hh.ne'] at hm
  linarith only [hm]

end LogRank.StatePick

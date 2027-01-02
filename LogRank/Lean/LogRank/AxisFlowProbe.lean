module

public import LogRank.AxisFlowBack

/-! Cost the nonterminal part of the multiplier and its right inverse without paying the number of bands. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

def visible (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (N : ℕ) (t : ℝ) (k : I) :=
  m N (clock V a κ N k) t

theorem visible_sq (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) (k : I) :
    visible V a κ N t k ^ 2 ≤
      (4*(κ * exp ((a:ℝ)*t))^2) * (Arc.Sharp.axis V).d k := by
  have h := m_sq_bound V ha hk N t k
  rw [x_sq,← mul_assoc] at h
  exact (pow_le_pow_of_le_one (m_nonneg N _ t) (m_le_one _ ht) (by omega : a ≤ 2)).trans h

theorem visible_sq_first (V : Matrix I J ℝ) (hk : 0 < κ)
    (N : ℕ) (t : ℝ) (k : I) :
    visible V 1 κ N t k ^ 2 ≤
      (4*(κ * exp t)^2)^2 * (Arc.Sharp.axis V).d k ^ 2 := by
  have h := m_sq_bound V (Or.inl rfl) hk N t k
  rw [x_sq,← mul_assoc,pow_one,Nat.cast_one,one_mul] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (m_nonneg _ _ _) h _

variable [DecidableEq I]

def probe (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (N : ℕ) (t : ℝ) :=
  axes V * diagonal (visible V a κ N t)

theorem probe_short (V : Matrix I J ℝ) (a : ℕ) (κ : ℝ) (ht : t ≤ bandTime (N+1)) :
    Moment.Contractive (probe V a κ N t) := by
  intro y
  rw [Moment.test_cov,probe,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal _),axes_right_of,Matrix.mul_one,diagonal_mul_diagonal]
  simp only [dotProduct,mulVec_diagonal]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  have he : visible V a κ N t k * visible V a κ N t k ≤ 1 :=
    (mul_le_of_le_one_left (m_nonneg _ _ _) (m_le_one _ ht)).trans (m_le_one _ ht)
  exact mul_le_of_le_one_left (mul_self_nonneg _) he

theorem probe_mass (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) :
    Angle.mass (probe V a κ N t) ≤ 4 * (κ * exp ((a:ℝ)*t))^2 * Angle.mass V := by
  rw [Angle.mass,Matrix.trace_mul_comm,probe,transpose_mul,diagonal_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (diagonal _),axes_right_of,Matrix.mul_one,
    diagonal_mul_diagonal,trace_diagonal,Angle.mass,← (Arc.Sharp.axis V).sum_d,Finset.mul_sum]
  exact sum_le_sum fun k _ => by rw [← sq]; exact visible_sq V ha hk ht k

theorem probe_factor (V : Matrix I J ℝ) (ha : a = 1 ∨ a = 2) (hk : 0 < κ)
    (ht : t ≤ bandTime (N+1)) :
    V * back V (visible V a κ N t) = probe V a κ N t ∧
      Cost (back V (visible V a κ N t)) (4 * (κ * exp ((a:ℝ)*t))^2) :=
  ⟨back_factor (visible_sq V ha hk ht),back_cost (visible_sq V ha hk ht) (by positivity)⟩

theorem first_mass (V : Matrix I J ℝ) (hk : 0 < κ) (N : ℕ) (t : ℝ) :
    Angle.mass (back V (visible V 1 κ N t)) ≤ (4 * (κ * exp t)^2)^2 * Angle.mass V :=
  back_mass (visible_sq_first V hk N t)

end LogRank.AxisFlow

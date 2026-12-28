module

public import PairBBound.Residual

/-! PAIR-CHARTS. Orthogonal correction of both linear equations before correcting rank. -/
@[expose] public section
namespace MultiplicationBudget.PairBBound
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB

variable {z : Data} {p q R : ℝ}

def cond (z : Data) (p q : ℝ) :=
  q*z.2.1 2+p*z.1 4 = 0 ∧ q*z.2.1 3+p*z.1 7 = 0

def project (z : Data) (p q : ℝ) : Data :=
  let e := q*z.2.1 2+p*z.1 4
  let f := q*z.2.1 3+p*z.1 7
  (![z.1 0,z.1 1,z.1 2,z.1 3,z.1 4-p*e,z.1 5,z.1 6,z.1 7-p*f],
   ![z.2.1 0,z.2.1 1,z.2.1 2-q*e,z.2.1 3-q*f],z.2.2)

lemma projection (z : Data) (hp : (p,q) ∈ circle) : cond (project z p q) p q := by
  change p^2+q^2=1 at hp
  constructor <;> simp [project]
  · linear_combination -(q*z.2.1 2+p*z.1 4)*hp
  linear_combination -(q*z.2.1 3+p*z.1 7)*hp

lemma controls {w : Data} (hr : 0 ≤ R)
    (hp : ∀ i, |z.1 i-w.1 i| ≤ R)
    (ha : ∀ i, |z.2.1 i-w.2.1 i| ≤ R)
    (hn : ∀ i, |z.2.2 i-w.2.2 i| ≤ R) : dist z w ≤ R := by
  rw [dist_eq_norm,Prod.norm_def,max_le_iff,Prod.snd_sub,Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg hr).mpr ?_,(pi_norm_le_iff_of_nonneg hr).mpr ?_,
    (pi_norm_le_iff_of_nonneg hr).mpr ?_⟩
  · intro i;rw [Real.norm_eq_abs];exact hp i
  · intro i;rw [Real.norm_eq_abs];exact ha i
  intro i;rw [Real.norm_eq_abs];exact hn i

lemma circle_bounds (hp : (p,q) ∈ circle) : |p| ≤ 1 ∧ |q| ≤ 1 := by
  change p^2+q^2=1 at hp
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg p,sq_nonneg q]

lemma correction_size (z : Data) (v : Angle) :
    dist (project z v.1.1 v.1.2) z ≤ cost z v := by
  obtain ⟨p,q⟩ := circle_bounds (p := v.1.1) (q := v.1.2) v.property
  have hb := cost_nonneg z v
  have hm : |v.1.2*z.2.1 2+v.1.1*z.1 4| ≤ cost z v ∧
      |v.1.2*z.2.1 3+v.1.1*z.1 7| ≤ cost z v := by
    have hh : 0 ≤ rankError z v.1.1 v.1.2 := wedge_nonnegative _ _
    unfold cost
    exact ⟨by linarith [abs_nonneg (v.1.2*z.2.1 3+v.1.1*z.1 7)],
      by linarith [abs_nonneg (v.1.2*z.2.1 2+v.1.1*z.1 4)]⟩
  have mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ cost z v) :
      |a| * |b| ≤ cost z v := by
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply controls hb
  · intro i
    fin_cases i <;> simp [project,hb]
    · exact mul p hm.1
    exact mul p hm.2
  · intro i
    fin_cases i <;> simp [project,hb]
    · exact mul q hm.1
    exact mul q hm.2
  intro i;simp [project,hb]

end
end MultiplicationBudget.PairBBound

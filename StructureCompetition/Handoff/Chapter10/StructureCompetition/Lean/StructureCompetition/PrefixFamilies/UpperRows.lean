module

public import StructureCompetition.PrefixFamilies.Scaled

/-! PREFIX-CONTACT §3. Upper residual rows of degrees twelve, eleven and ten. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

lemma beyond {P : ℝ[X]} {n m : ℕ} (h : P.natDegree ≤ n) (hi : n < m) : P.coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)

theorem six_square_rows {n : ℝ[X]} (m : n.Monic) (d : n.natDegree = 6) :
    (n^2).coeff 12 = 1 ∧ (n^2).coeff 11 = 2*n.coeff 5 ∧
    (n^2).coeff 10 = 2*n.coeff 4 + (n.coeff 5)^2 := by
  have head : n.coeff 6 = 1 := by rw [←d,m.coeff_natDegree]
  refine ⟨?_,?_,?_⟩ <;>
    rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp (disch := decide) [Finset.sum_range_succ,head,beyond d.le]
  all_goals ring

theorem power_head {p q : ℝ[X]} {s : ℕ} (m : p.Monic) (d : p.natDegree = s)
    (h : q.natDegree ≤ 12-s) (hi : s ≤ 12) : (p*q).coeff 12 = q.coeff (12-s) := by
  have head : p.coeff s = 1 := by rw [←d,m.coeff_natDegree]
  calc
    _ = (p*q).coeff (s+(12-s)) := by rw [Nat.add_sub_of_le hi]
    _ = _ := by rw [coeff_mul_add_eq_of_natDegree_le d.le h,head,one_mul]

theorem eleven_cross {p q : ℝ[X]} (m : p.Monic) (d : p.natDegree = 11)
    (h : q.natDegree ≤ 1) : (p*q).coeff 11 = q.coeff 0 + p.coeff 10*q.coeff 1 := by
  have head : p.coeff 11 = 1 := by rw [←d,m.coeff_natDegree]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp (disch := decide) [Finset.sum_range_succ,head,beyond h]
  ring

theorem ten_cross {p q : ℝ[X]} (m : p.Monic) (d : p.natDegree = 10)
    (h : q.natDegree ≤ 2) : (p*q).coeff 11 = q.coeff 1 + p.coeff 9*q.coeff 2 ∧
      (p*q).coeff 10 = q.coeff 0 + p.coeff 9*q.coeff 1 + p.coeff 8*q.coeff 2 := by
  have head : p.coeff 10 = 1 := by rw [←d,m.coeff_natDegree]
  constructor <;> rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp (disch := decide) [Finset.sum_range_succ,head,beyond h,beyond d.le]
  all_goals ring

end
end StructureCompetition.PrefixFamilies

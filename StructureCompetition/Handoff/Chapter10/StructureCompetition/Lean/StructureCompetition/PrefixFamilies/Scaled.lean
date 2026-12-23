module

public import StructureCompetition.PrefixFamilies.Rigidity

/-! PREFIX-CONTACT §3. Normalize a nonzero sextic pivot before solving the remaining low rows. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

variable {s : ℕ} {W M Y N B : ℝ[X]}

def scaledRoot (M W : ℝ[X]) (a : ℝ) := C (a^2)⁻¹ * (M-W)
def scaledArm (N : ℝ[X]) (a : ℝ) := C a⁻¹ * N

theorem arm_unit (hn : N.natDegree ≤ 6) (ha : N.coeff 6 ≠ 0) :
    (scaledArm N (N.coeff 6)).Monic ∧ (scaledArm N (N.coeff 6)).natDegree = 6 := by
  have h : (scaledArm N (N.coeff 6)).natDegree ≤ 6 :=
    (natDegree_C_mul_le _ _).trans hn
  have e : (scaledArm N (N.coeff 6)).coeff 6 = 1 := by
    rw [scaledArm,coeff_C_mul,inv_mul_cancel₀ ha]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h e,
    natDegree_eq_of_le_of_coeff_ne_zero h (e.trans_ne one_ne_zero)⟩

theorem compare_row (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (lower : 10 ≤ s) (upper : s ≤ 12)
    (hn : N.natDegree ≤ 6) (hb : B.natDegree ≤ 6)
    (eq : Y = M^2-N^2+B) (i : ℕ) (hi : s ≤ i) :
    2*(W*(M-W)).coeff i = (N^2).coeff i := by
  have cap := difference_cap h ms md upper hn hb eq
  have small : ((M-W)^2).natDegree < i := by rw [natDegree_pow];omega
  have rel : W*(M-W)+W*(M-W) = N^2-B-(W^2-Y)-(M-W)^2 := by rw [eq];ring
  have c := congrArg (fun P : ℝ[X] => P.coeff i) rel
  rw [coeff_add,coeff_sub,coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt small,
    coeff_eq_zero_of_natDegree_lt (h.error.trans_le hi),
    coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega),sub_zero,sub_zero,sub_zero] at c
  rwa [two_mul]

theorem scaled_compare (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (lower : 10 ≤ s) (upper : s ≤ 12)
    (hn : N.natDegree ≤ 6) (hb : B.natDegree ≤ 6)
    (eq : Y = M^2-N^2+B) (a : ℝ) (i : ℕ) (hi : s ≤ i) :
    2*(W*scaledRoot M W a).coeff i = ((scaledArm N a)^2).coeff i := by
  have c := compare_row h ms md lower upper hn hb eq i hi
  rw [scaledRoot,scaledArm,mul_left_comm W,mul_pow,←map_pow,inv_pow,
    coeff_C_mul,coeff_C_mul,←c]
  ring

end
end StructureCompetition.PrefixFamilies

module

public import StructureCompetition.PrefixFamilies.Root

/-! PREFIX-CONTACT §3. Rigidity of the top rows, including the zero sextic coefficient. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

variable {s : ℕ} {W M Y N B : ℝ[X]}

theorem root_difference (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (smax : s ≤ 12) (cap : (M^2-Y).natDegree ≤ 12) :
    (M-W).natDegree ≤ 12-s := by
  by_cases eq : M = W
  · simp [eq]
  obtain ⟨deg,ne⟩ := equal_head_sum ms md h.monic h.degree
  have bound := (natDegree_sub_le _ _).trans
    (max_le cap (h.error.le.trans smax))
  rw [show M^2-Y-(W^2-Y) = (M-W)*(M+W) by ring,natDegree_mul (sub_ne_zero.mpr eq) ne,
    deg] at bound
  omega

theorem difference_cap (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (smax : s ≤ 12) (hn : N.natDegree ≤ 6)
    (hb : B.natDegree ≤ 6) (eq : Y = M^2-N^2+B) : (M-W).natDegree ≤ 12-s := by
  apply root_difference h ms md smax
  rw [eq,show M^2-(M^2-N^2+B) = N^2-B by ring]
  have high : (N^2).natDegree ≤ 12 := by rw [natDegree_pow];omega
  exact (natDegree_sub_le ..).trans (max_le high (by omega))

theorem sextic_zero (h : RootAtInfinity s Y W) (ms : M.Monic)
    (md : M.natDegree = s) (lower : 11 ≤ s) (hn : N.natDegree ≤ 6)
    (hb : B.natDegree ≤ 6) (eq : Y = M^2-N^2+B) (hz : N.coeff 6 = 0) :
    M = W ∧ (W^2-Y).coeff 11 = 0 ∧ (W^2-Y).coeff 10 = (N.coeff 5)^2 := by
  have small : N.natDegree ≤ 5 := Nat.le_of_lt_succ (lose_row (by decide) hn hz)
  have bound : (N^2).natDegree ≤ 10 := by rw [natDegree_pow];omega
  have high : (N^2-B).natDegree ≤ 10 := (natDegree_sub_le ..).trans (max_le bound (by omega))
  have id : M^2-Y = N^2-B := by rw [eq];ring
  have same : M = W :=
    RootAtInfinity.unique ⟨ms,md,by rw [id];omega⟩ h
  refine ⟨same,?_,?_⟩
  · rw [←same,id]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [←same,id,coeff_sub,coeff_eq_zero_of_natDegree_lt (show B.natDegree < 10 by omega),
    sub_zero,pow_two,show 10 = 5+5 by rfl,coeff_mul_add_eq_of_natDegree_le small small,pow_two]

end
end StructureCompetition.PrefixFamilies

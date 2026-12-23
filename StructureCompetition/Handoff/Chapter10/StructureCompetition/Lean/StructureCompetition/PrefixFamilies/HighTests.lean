module

public import StructureCompetition.PrefixFamilies.Comparison
public import StructureCompetition.PrefixFamilies.Parameters

/-! PREFIX-CONTACT §3, equation (3). A finite row test for the last free readout. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial
open scoped Polynomial
noncomputable section

variable {s : ℕ} {Y W n D : ℝ[X]} {a : ℝ} {θ : Parameters}

theorem comparison_degree (root : RootAtInfinity s Y W) (low : 10 ≤ s) (high : s ≤ 12)
    (h : Correction s W n D) (a : ℝ) :
    (comparison a Y W D).Monic ∧ (comparison a Y W D).natDegree = 12 := by
  have r := (natDegree_C_mul_le ((a^2)⁻¹) (W^2-Y)).trans_lt root.error
  have q := (natDegree_C_mul_le (a^2) (D^2))
  rw [natDegree_pow] at q
  have short := h.short
  have cap : (comparison a Y W D).natDegree ≤ 12 := by
    rw [comparison, mul_assoc (C 2)]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le
      (r.le.trans high) ((natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans
        (by rw [h.degree];omega))))) (by omega))
  have head : (comparison a Y W D).coeff 12 = 1 := by
    rw [comparison,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (r.trans_le high),
      coeff_eq_zero_of_natDegree_lt (show (C (a^2) * D^2).natDegree < 12 by omega),
      mul_assoc (C 2),coeff_C_mul,power_head h.main h.degree h.short high,h.high high]
    norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ cap head,
    natDegree_eq_of_le_of_coeff_ne_zero cap (head.trans_ne one_ne_zero)⟩

def LowTests (θ : Parameters) (n J : ℝ[X]) :=
  (∀ i, 7 ≤ i → i ≤ 11 → J.coeff i = 0) ∧ missing θ n = 0 ∧ missing θ J = 0

theorem tests_iff (root : RootAtInfinity s Y W) (low : 10 ≤ s) (high : s ≤ 12)
    (h : Correction s W n D) :
    LowTests θ n (discrepancy a Y W D n) ↔
      n ∈ space θ ∧ discrepancy a Y W D n ∈ space θ := by
  obtain ⟨m,d⟩ := comparison_degree root low high h a
  have cap : (discrepancy a Y W D n).natDegree ≤ 12 := by
    apply (natDegree_sub_le ..).trans
    rw [natDegree_pow,h.six,d]
    decide
  have head : (discrepancy a Y W D n).coeff 12 = 0 := by
    have hh : (comparison a Y W D).coeff 12 = 1 := by rw [← d,m.coeff_natDegree]
    rw [discrepancy,coeff_sub,hh,(six_square_rows h.unit h.six).1,sub_self]
  rw [mem_space,mem_space]
  constructor
  · rintro ⟨rows,hn,hj⟩
    refine ⟨⟨h.six.le,hn⟩,?_,hj⟩
    by_contra! gt
    have eq : (discrepancy a Y W D n).leadingCoeff = 0 := by
      rw [leadingCoeff]
      rcases cap.eq_or_lt with h12 | h11
      · rwa [h12]
      exact rows _ gt (by omega)
    have z := leadingCoeff_eq_zero.mp eq
    simp [z] at gt
  rintro ⟨⟨_,hn⟩,hj,hj'⟩
  exact ⟨fun i lo _ => beyond hj lo,hn,hj'⟩

def shortComparison (a : ℝ) (Y W D n : ℝ[X]) :=
  C (a^2)⁻¹ * (W^2-Y) + C 2 * W * D - n^2

theorem omit_square (h : Correction s W n D) (hi : 11 ≤ s) :
    discrepancy a Y W D n ∈ space θ ↔ shortComparison a Y W D n ∈ space θ := by
  have tiny : C (a^2) * D^2 ∈ space θ := by
    apply small_mem
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_pow]
    have := h.short
    omega
  have eq : discrepancy a Y W D n = shortComparison a Y W D n + C (a^2) * D^2 := by
    rw [discrepancy,comparison,shortComparison]
    ring
  rw [eq]
  constructor
  · intro e
    simpa using (space θ).sub_mem e tiny
  intro e
  exact (space θ).add_mem e tiny

end
end StructureCompetition.PrefixFamilies

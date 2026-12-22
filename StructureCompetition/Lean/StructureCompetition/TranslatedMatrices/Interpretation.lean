module

public import StructureCompetition.TranslatedMatrices.Integral

/-! Translation is ordinary composition, and the quadratic lower bound is a matrix inequality. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter Polynomial
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

lemma polynomial_coeff (x : Vec n) (i : Fin n) : (polynomial x).coeff i.val = x i := by
  rw [polynomial,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_monomial]
    simp [Fin.val_injective.ne h]
  simp

lemma translated_high (x : Vec n) (t : ℝ) {m : ℕ} (hm : n ≤ m) :
    ((polynomial x).comp (X + C t)).coeff m = 0 := by
  rw [← taylor_apply,polynomial,map_sum,finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [taylor_coeff,hasseDeriv_monomial,Nat.choose_eq_zero_of_lt (i.isLt.trans_le hm)]
  simp

theorem polynomial_translate (x : Vec n) (t : ℝ) :
    polynomial (move n t *ᵥ x) = (polynomial x).comp (X + C t) := by
  ext m
  by_cases h : m < n
  · exact (polynomial_coeff _ ⟨m,h⟩).trans (actual_move _ _ _)
  rw [translated_high x t (not_lt.mp h)]
  simpa using translated_high (move n t *ᵥ x) 0 (not_lt.mp h)

lemma shift_symm {A : Mat n} (hs : A.IsSymm) (t : ℝ) : (shift A t).IsSymm := by
  unfold IsSymm shift
  rw [transpose_mul,transpose_mul,transpose_transpose,hs.eq,Matrix.mul_assoc]

lemma lower_psd {B : Mat n} (hs : B.IsSymm) (r : ℝ) :
    (B + r • (1 : Mat n)).PosSemidef ↔ ∀ x : Vec n, -r * (x ⬝ᵥ x) ≤ quad B x := by
  have hh : (r • (1 : Mat n)).IsSymm := by
    unfold IsSymm
    rw [transpose_smul,transpose_one]
  rw [psd_iff (hs.add hh)]
  exact forall_congr' fun x => by
    rw [quad_add,show quad (r • (1 : Mat n)) x = r*(x ⬝ᵥ x) by
      rw [quad,pair,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]]
    constructor <;> intro <;> linarith

theorem lower_iff {A : Mat n} (hs : A.IsSymm) (κ : ℝ) :
    Lower A κ ↔ ∃ C ≥ (0:ℝ), ∀ᶠ t : ℝ in atTop,
      (shift A t + (C/t^κ) • (1 : Mat n)).PosSemidef := by
  simp only [Lower,lower_psd (shift_symm hs _)]

end

end StructureCompetition.TranslatedMatrices

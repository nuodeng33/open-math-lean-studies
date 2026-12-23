module

public import StructureCompetition.IsolatedGaps.Seeds

/-! All four displayed minors are sampled in the strict part of the intended fold, for every location. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable (l : Level) (σ : Side)

lemma seedB_bound : (seedB l σ).natDegree ≤ l.degree-4 := by
  have h := l.degree_pos
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (by rw [natDegree_X];omega)
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (by rw [natDegree_X_pow];omega)
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (by rw [natDegree_X_pow];omega)
  apply (natDegree_add_le ..).trans
  refine max_le ?_ (by rw [natDegree_X_pow];omega)
  exact (natDegree_C_mul_X_pow_le ..).trans (by omega)

lemma seed_head : Head l (seedQ l σ) 1 1 (parG l σ) := by
  have hy := head_add l 1 1 (seedB_bound l σ)
  have h := l.degree_pos
  have he : (seedB l σ).coeff (l.degree-5) = (parG l σ:ℝ) := by
    simp only [seedB,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
    split_ifs <;> first | omega | ring
  rwa [he] at hy

def seedReduced (l : Level) (σ : Side) : ℝ[X] :=
  C (parG l σ:ℝ)*X^(l.degree-5)+X^11 -
    (C (parU l σ:ℝ)*X^6 + X^5 + C ((parU l σ:ℝ)+1)*X^3)

lemma seed_reduced_off : Off (rows l) (seedReduced l σ) := by
  intro j hj
  have he : j ≠ l.degree-5 := by have := rows_bounded l hj;have := cap_gap l;omega
  have h : j ≠ 11 ∧ j ≠ 6 ∧ j ≠ 5 ∧ j ≠ 3 := by
    cases l <;> simp only [rows,baseRows,Finset.mem_insert,Finset.mem_singleton] at hj <;> omega
  simp only [seedReduced,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right he,
    ite_eq_right h.1,ite_eq_right h.2.1,ite_eq_right h.2.2.1,ite_eq_right h.2.2.2]
  ring

theorem seed_projection :
    residual l σ (seedQ l σ) 1 (parG l σ) = seedReduced l σ := by
  let P := witnessPrefix l σ
  rw [residual,reduced,tail,seedQ,add_sub_cancel_left]
  apply ((strip_rule P l).eq_iff (seed_reduced_off l σ)).mpr
  have hh : P.H+X^2+X ∈ old P l :=
    old_V _ _ (P.V.add_mem (P.V.add_mem (U_le_V _ (H_mem _))
      (early_le_V _ early_X2)) (early_le_V _ early_X))
  convert hh using 1
  dsimp only [P,seedB,seedReduced]
  rw [← real_H]
  simp only [realizeTerms,listH,Int.cast_add,Int.cast_one,C_1]
  ring

theorem seed_strict (c : ℝ) :
    threshold σ 1 < radius l σ c (residual l σ (seedQ l σ) 1 (parG l σ)) := by
  rw [seed_projection,radius]
  have hh := l.degree_pos
  apply lt_of_lt_of_le _ (normSq_row _ _ (i := 6) (by omega))
  have he : 6 ≠ l.degree-5 := by omega
  simp only [seedReduced,unitRow,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,
    ite_eq_right he]
  cases σ <;> cases l <;> norm_num [threshold,Side.sign,parU,Level.k,paramA]

end

end StructureCompetition.IsolatedGaps

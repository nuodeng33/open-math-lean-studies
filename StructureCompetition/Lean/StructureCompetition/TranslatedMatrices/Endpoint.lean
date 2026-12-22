module

public import StructureCompetition.TranslatedMatrices.Ray

/-! The rank-one example for the endpoint of the decay inequality. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

namespace Endpoint

def bad : Mat 2 := !![-1,0;0,1]
def extra : Mat 2 := !![1,0;0,0]

lemma bad_symm : bad.IsSymm := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma extra_symm : extra.IsSymm := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma form_bad (x : Vec 2) : quad bad x = -(x 0)^2 + (x 1)^2 := by
  simp [quad,pair,bad,mulVec,dotProduct,Fin.sum_univ_two]
  ring

lemma form_extra (x : Vec 2) : quad extra x = (x 0)^2 := by
  simp [quad,pair,extra,mulVec,dotProduct,Fin.sum_univ_two,sq]

lemma moved (t : ℝ) (x : Vec 2) :
    (move 2 t)ᵀ *ᵥ x = ![x 0,t*x 0+x 1] := by
  ext i
  fin_cases i <;> norm_num [move,mulVec,dotProduct,Fin.sum_univ_two,Nat.choose]

lemma moved_bad (t : ℝ) (x : Vec 2) :
    quad (shift bad t) x = -(x 0)^2 + (t*x 0+x 1)^2 := by
  rw [quad,pair_shift,moved,← quad,form_bad]
  rfl

lemma bad_lower : Lower bad 2 := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  intro x
  rw [moved_bad,Real.rpow_two,← neg_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simp only [dotProduct,Fin.sum_univ_two]
  nlinarith only [sq_nonneg ((t^2-1)*x 0 + t*x 1),sq_nonneg (t*x 0+x 1)]

lemma extra_lower : Lower extra 2 := by
  refine ⟨0,le_rfl,Eventually.of_forall ?_⟩
  intro t x
  rw [quad,pair_shift,← quad,form_extra,zero_div,neg_zero,zero_mul]
  exact sq_nonneg _

lemma bad_indefinite : ¬ bad.PosSemidef := by
  intro h
  have hh := (psd_iff bad_symm).mp h ![1,0]
  norm_num [form_bad] at hh

lemma total_rank : (bad+extra).rank = 1 := by
  have he : bad + extra = vecMulVec ![0,1] ![0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bad,extra,vecMulVec_apply]
  have hle : (bad+extra).rank ≤ 1 := he.symm ▸ rank_vecMulVec_le _ _
  have hn : bad+extra ≠ 0 := by
    intro h
    have hh := congrArg (fun A : Mat 2 => A 1 1) h
    norm_num [bad,extra] at hh
  exact le_antisymm hle (Nat.one_le_iff_ne_zero.mpr (mt zero_rank hn))

theorem sharp :
    ∃ B C : Mat 2, B.IsSymm ∧ C.IsSymm ∧ Lower B 2 ∧ Lower C 2 ∧
      (B+C).rank = 1 ∧ ¬ B.PosSemidef :=
  ⟨bad,extra,bad_symm,extra_symm,bad_lower,extra_lower,total_rank,bad_indefinite⟩

end Endpoint

end

end StructureCompetition.TranslatedMatrices

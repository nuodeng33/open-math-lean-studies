import KSFinalObliqueBound

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev table := system (d := 1) one_ne_zero
abbrev euclidean := Energy.frobenius ℚ KSFull.C
def north := table.E 0
def south := table.E 1
def plus := north + south
def minus := north - south


theorem north_eq : north = (eqAxis 0).transpose := by
  change (axes 1 0).transpose = _
  norm_num [axes,pos]

theorem south_eq : south = (eqAxis 3).transpose := by
  change (axes 1 (Fin.succ 0)).transpose = _
  norm_num [axes,eV,companion]

theorem north_t : north.transpose = north := by
  rw [north_eq,Matrix.transpose_transpose,rational_adjoint,show eps 0 = 1 by decide,
     Int.cast_one,one_smul]

theorem south_t : south.transpose = -south := by
  rw [south_eq,Matrix.transpose_transpose,rational_adjoint,show eps 3 = -1 by decide,
    Int.cast_neg,Int.cast_one,neg_smul,one_smul,neg_neg]

theorem north_sq : north*north=1 := by
  change table.E 0 * table.E 0 = _
  rw [table.sq,show table.ν 0 = 1 from rfl,one_smul]

theorem south_sq : south*south= -1 := by
  change table.E 1 * table.E 1 = _
  rw [table.sq,show table.ν 1 = -1 from rfl,neg_smul,one_smul]

theorem polar_anti : north*south = -(south*north) := table.anti 0 1 (by decide)

theorem null_pair :
    plus.transpose = minus ∧ minus.transpose = plus ∧ plus*plus = 0 ∧ minus*minus=0 := by
  constructor
  · rw [plus,minus,Matrix.transpose_add,north_t,south_t,sub_eq_add_neg]
  constructor
  · rw [minus,plus,Matrix.transpose_sub,north_t,south_t,sub_neg_eq_add]
  constructor
  · rw [plus,add_mul,mul_add,mul_add,north_sq,south_sq,polar_anti]
    abel
  · rw [minus,sub_mul,mul_sub,mul_sub,north_sq,south_sq,polar_anti]
    abel

theorem null_metric :
    euclidean.sq plus=64 ∧ euclidean.sq minus=64 ∧ euclidean.B plus minus=0 := by
  have hn : euclidean.sq north = 32 := by
    rw [Energy.sq,Energy.frobenius_val,north_t,north_sq,Matrix.trace_one]
    norm_num [KSFull.C]
  have hs : euclidean.sq south = 32 := by
    rw [Energy.sq,Energy.frobenius_val,south_t,neg_mul,south_sq,neg_neg,Matrix.trace_one]
    norm_num [KSFull.C]
  have hm : euclidean.B north south = 0 := by
    rw [Energy.frobenius_val,north_t]
    have h := Matrix.trace_mul_comm north south
    rw [polar_anti,Matrix.trace_neg] at h
    rw [Matrix.trace_mul_comm]
    linarith
  constructor
  · rw [plus,Energy.sq_add,hn,hs,hm]
    norm_num
  constructor
  · rw [minus,Energy.sq_sub,hn,hs,hm]
    norm_num
  · rw [Energy.frobenius_val,null_pair.1,null_pair.2.2.2,Matrix.trace_zero]

theorem line_pos (d : ℚ) :
    (pos d).transpose = (d/2) • plus + (1/2:ℚ) • minus := by
  rw [plus,minus,north_eq,south_eq,pos,Matrix.transpose_add,
      Matrix.transpose_smul,Matrix.transpose_smul]
  module

end Actual

end
end KSFinal

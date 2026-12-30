import KSFullGramProbe

namespace KSGram
open KSFull KSClifford NineTable Finset
open scoped Matrix
noncomputable section

theorem mixedD (u v : V6) : inner (mixed u v) D = 0 := by
  have a (i j : Fin 6) : inner (S i*S j) D = 0 := by
    have n : ∃ k : Fin 6, i ≠ k ∧ j ≠ k := by
      exact (show ∀ i j : Fin 6, ∃ k : Fin 6, i ≠ k ∧ j ≠ k by decide +kernel) i j
    obtain ⟨k,r,s⟩ := n
    exact crossZero (negAxis k).skew (pairCommutes (negAnti j k s) (negAnti i k r)).symm
       (negAxis k).d
  have b (i j : Fin 6) : inner D (S i*S j) = 0 := (innerComm D _).trans (a i j)
  rw [innerComm,mixed,negVec,negVec]
  have step {α : Type} [Fintype α] (X : α → M ℝ) :
      inner D (∑ i, X i) = ∑ i, inner D (X i) := by
    simp only [inner,mul_sum,Matrix.trace_sum]
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,step,innerScale,b,mul_zero,sum_const_zero]

theorem mixedResidual (u v : V6) (i : Fin 6) : inner (mixed u v) (residual u v i) = 0 :=
  crossZero quat.d (pairCommutes (vecCommutes u).2.2.2 (vecCommutes v).2.2.2).symm
    (opposite (residualD u v i))

namespace Ortho
variable {u v : V6} (o : Ortho u v)
include o

theorem mixNorm : inner (mixed u v) (mixed u v) = 32 := sympLength o.window.sympMix

theorem mixEigen :
    core A B D (negVec u) (negVec v) (mixed u v) = (16:ℝ) • mixed u v := by
  have k : shared A B (negVec u) (negVec v) (mixed u v) := o.window.sharedExtra
  obtain ⟨_,a,b,s,t⟩ := k
  simp only [core,LinearMap.sub_apply,oneApply,innerComm D (mixed u v),mixedD,zero_div,
    zero_smul,sub_zero,pairOp,minusApply,basic,plusApply,LinearMap.id_apply,map_add,map_sub,
    map_neg,conByCommutator quat.a a,conByCommutator quat.b b,conByAnti o.window.k.skew s,
    conByAnti o.window.l.skew t]
  module

theorem seeAtom (i j : C) :
    inner (mixed u v) (core A B D (negVec u) (negVec v) (atom i j)) =
      32 * mixed u v i j := by
  have h : (mixed u v)ᵀ = -mixed u v := o.window.sympMix.1
  rw [←o.window.coreAverage.selfAdjoint,o.mixEigen,innerComm,innerScale,
    innerAtom _ _ _ h]
  ring

theorem seeAll :
    (∑ i, ∑ j, inner (mixed u v) (core A B D (negVec u) (negVec v) (atom i j)) ^ 2) =
      32768 := by
  simp only [o.seeAtom,mul_pow,←mul_sum]
  simp only [pow_two]
  rw [←innerApply,o.mixNorm]
  norm_num

end Ortho
end
end KSGram

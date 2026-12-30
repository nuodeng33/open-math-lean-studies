import KSFinalEvenBasis
import Mathlib.LinearAlgebra.Trace

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


def regularTrace (Q : QuadraticForm K M) : CliffordAlgebra Q →ₗ[K] K :=
  (LinearMap.trace K (CliffordAlgebra Q)).comp (Algebra.lmul K (CliffordAlgebra Q)).toLinearMap

theorem regularTrace_cyclic (x y : CliffordAlgebra Q) :
    regularTrace Q (x*y) = regularTrace Q (y*x) := by
  simp only [regularTrace,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]
  exact LinearMap.trace_mul_comm K _ _

theorem regularTrace_one [Invertible (2:K)] [CharZero K] {n : ℕ} (B : Frame Q n) :
    regularTrace Q 1 ≠ 0 := by
  let := finite_clifford Q B.b
  rw [regularTrace,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_one,LinearMap.trace_one,
    rank_clifford Q B.b]
  exact Nat.cast_ne_zero.mpr (by positivity)

variable {n : ℕ}
namespace Frame
variable (B : Frame Q n) [Invertible (2:K)]

theorem trace_nonempty_basic {s : Finset (Fin n)} (hs : s ≠ ∅) :
    regularTrace Q (B.basic s).val = 0 := by
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
  exact B.tests.trace_odd (regularTrace Q) regularTrace_cyclic i _
    ((B.tests_basic i s).trans (ite_eq_left hi))

include B in
theorem trace_reverse (x : even Q) : regularTrace Q (reverse x.val) = regularTrace Q x.val := by
  obtain ⟨f,rfl⟩ := B.combine_bijective.2 x
  have h : (B.combine f).val = ∑ s, f s • (B.basic s).val := by
    change (even Q).val.toLinearMap (∑ s, f s • B.basic s) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,map_smul]
  by_cases hs : s = ∅
  · subst s
    rw [basic,Finset.toList_empty]
    change f ∅ • regularTrace Q (reverse 1) = f ∅ • regularTrace Q 1
    rw [reverse.map_one]
  · obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
    have hh : B.tests.τ i (reverse (B.basic s).val) = -(reverse (B.basic s).val) := by
      apply (B.tests.isUnit i).mul_right_cancel
      rw [B.tests.shift,neg_mul]
      have ha := B.tests.shift i (B.basic s).val
      rw [tests_basic,ite_eq_left hi,neg_mul] at ha
      have hv := congrArg reverse ha
      rw [map_neg, reverse.map_mul, reverse.map_mul] at hv
      change -(reverse (ι Q (B.b i.succ)) * _) = _ * reverse (ι Q (B.b i.succ)) at hv
      rw [reverse_ι] at hv
      exact neg_eq_iff_eq_neg.mp hv
    rw [B.trace_nonempty_basic hs,B.tests.trace_odd (regularTrace Q) regularTrace_cyclic i _ hh]

end Frame
end
end KSFinal

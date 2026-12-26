import ReverseFreeEval
import TiltedDegree
namespace MF25.ChapterSix.InverseNine
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.HistoryJets
open scoped Polynomial
noncomputable section

/-- The largest nonzero scalar coordinate survives in its genuine degree row,
regardless of all lower coefficients and with arbitrary nonzero leading coefficients. -/
theorem pivot_sum_ne {s:Finset ℕ} {r:ℕ→Pol} {c:ℕ→ℝ}
    (basis:∀i∈s, r i≠0 ∧ (r i).natDegree=i)
    (ne : ∃i∈s,c i≠0) :
    ∃j∈s, c j≠0 ∧ (∑i∈s,C (c i)*r i).coeff j≠0 := by
  classical
  let t:=s.filter (fun i => c i ≠ 0)
  have nt:t.Nonempty:=by
    obtain ⟨i,hi,hc⟩:=ne; exact ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩⟩
  let j:=t.max' nt
  have hj:j∈t:=t.max'_mem nt
  obtain ⟨js,cj⟩:=Finset.mem_filter.mp hj
  refine ⟨j,js,cj,?_⟩
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem j js]
  · rw [coeff_C_mul]
    apply mul_ne_zero cj
    have h := leadingCoeff_ne_zero.mpr (basis j js).1
    simpa only [←coeff_natDegree,(basis j js).2] using h
  · intro i hi neq
    rw [coeff_C_mul]
    by_cases hc:c i=0
    · simp [hc]
    · have ij:i≤j:=Finset.le_max' t i (Finset.mem_filter.mpr ⟨hi,hc⟩)
      rw [coeff_eq_zero_of_natDegree_lt ((basis i hi).2.trans_lt (lt_of_le_of_ne ij neq)),mul_zero]

/-- A real program's repeated-head difference and the published constrained chart column share
the same left factor, differ only on declared high coordinates, and both have degree at most z.
Thus the new right coordinates ARE the chart's explicit values, even if those values contain
quadratic terms. No equations on these coordinates are input assumptions. -/
theorem forced_by_caps {s:Finset ℕ} {r:ℕ→Pol} {c:ℕ→ℝ} {L U W:Pol} {a z:ℕ}
    (basis:∀i∈s, r i≠0 ∧ (r i).natDegree=i)
    (high:∀i∈s,z<a+i) (nL:L≠0) (dL:L.natDegree=a)
    (dU:U.natDegree≤z) (dW:W.natDegree≤z)
    (diff: U-W=L*(∑i∈s,C (c i)*r i)) :
    (∀i∈s,c i=0) ∧ U=W := by
  classical
  have h : ∀i∈s,c i=0 := by
    by_contra! no
    obtain ⟨j,hj,_,nc⟩:=pivot_sum_ne basis no
    let M:=∑i∈s,C (c i)*r i
    have nM:M≠0:=by intro e; change M.coeff j ≠ 0 at nc; exact nc (by rw [e,coeff_zero])
    have dj:j≤M.natDegree:=le_natDegree_of_ne_zero nc
    have cap: (U-W).natDegree≤z := (natDegree_sub_le ..).trans (max_le dU dW)
    rw [diff,natDegree_mul nL nM,dL] at cap
    have:=high j hj
    omega
  refine ⟨h,sub_eq_zero.mp ?_⟩
  rw [diff,Finset.sum_eq_zero (fun i hi=>by rw [h i hi,map_zero,zero_mul]),mul_zero]
#print axioms forced_by_caps
end
end MF25.ChapterSix.InverseNine

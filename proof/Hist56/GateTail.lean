module
public import Hist56.BasisData
public import TiltedDegree

@[expose] public section

-- HighCoordinateUniqueness.lean
section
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
end

-- HighOneTwo.lean
section
namespace MF25.ChapterSix.InverseNine
open StructureCompetition.PencilSelection Polynomial MF25.ChapterSix.HistoryJets
noncomputable section
theorem nz_of_degree {f : Pol} {i:ℕ} (h:f.natDegree=i) (pos : 0 < i) : f≠0 := by
  intro e;rw [e,natDegree_zero] at h;omega
theorem high_one {i a z:ℕ} {L U W R:Pol} {c:ℝ} (pi : 0 < i) (pa : 0 < a) (hi : z < a+i)
    (dr:R.natDegree=i) (dl:L.natDegree=a) (du:U.natDegree≤z) (dw:W.natDegree≤z)
    (diff:U-W=L*(C c*R)) : c=0 ∧ U=W := by
  have e := forced_by_caps (s:={i}) (r:=fun _=>R) (c:=fun _=>c)
    (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj;exact ⟨nz_of_degree dr pi,dr⟩)
    (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj;exact hi)
    (nz_of_degree dl pa) dl du dw (by simpa using diff)
  exact ⟨e.1 _ (Finset.mem_singleton_self _),e.2⟩
theorem high_two {i j a z:ℕ} {L U W R T:Pol} {c d:ℝ}
    (pi : 0 < i) (pj : 0 < j) (pa : 0 < a) (ij:i≠j) (hi : z < a+i) (hj : z < a+j)
    (dr:R.natDegree=i) (dt:T.natDegree=j) (dl:L.natDegree=a) (du:U.natDegree≤z) (dw:W.natDegree≤z)
    (diff:U-W=L*(C c*R+C d*T)) : c=0 ∧ d=0 ∧ U=W := by
  let r:=fun k:ℕ=>if k=i then R else T
  let f:=fun k:ℕ=>if k=i then c else d
  have h := forced_by_caps (s:={i,j}) (r:=r) (c:=f) (a:=a) (z:=z) (L:=L) (U:=U) (W:=W)
  have ri:r i=R:=by simp [r]
  have rj:r j=T:=by simp [r,ij.symm]
  have e:=h (by intro k hk;rcases Finset.mem_insert.mp hk with h|h
                · subst k;exact ri ▸ ⟨nz_of_degree dr pi,dr⟩
                · obtain rfl:=Finset.mem_singleton.mp h; exact rj ▸ ⟨nz_of_degree dt pj,dt⟩)
    (by intro k hk;rcases Finset.mem_insert.mp hk with h|h
        · exact h ▸ hi
        · obtain rfl:=Finset.mem_singleton.mp h;exact hj)
    (nz_of_degree dl pa) dl du dw (by simpa [r,f,ij,ij.symm] using diff)
  refine ⟨by simpa [f] using e.1 i (by simp),?_,e.2⟩
  simpa [f,ij.symm] using e.1 j (by simp)
end
end MF25.ChapterSix.InverseNine
end

-- GateTailTools.lean
section
namespace MF25.ChapterSix.InverseNine
open StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord MF25.ChapterSix.HistoryJets Polynomial
noncomputable section
theorem tail_rep {a b z : ℕ} {l : GateWord} {v : Params} {V : Reg}
    (s : represents V (gatePivots ((a,b,z)::l)) (freeRows ((a,b,z)::l) v))
    (hz : z ∉ gatePivots l) : represents V (gatePivots l) (freeRows l v) := by
  intro i hi
  have e : i ≠ z := by rintro rfl;exact hz hi
  have h:=s i (Finset.mem_insert_of_mem hi)
  rw [old_row l v e] at h
  exact h
theorem raw_drop (a b z : ℕ) (l:GateWord) (v:Params) (h:z≠a+b) :
    freeRows ((a,b,z)::l) v z =
      head (gatePivots l) (freeRows l v) a (v (l.length+1) 0) *
      head (gatePivots l) (freeRows l v) b (v (l.length+1) 1) - freeRows l v (a+b) := by
  rw [new_row];simp only [nextRaw, h, ↓reduceIte]
theorem diff_factors (l x q r t : Pol) :
    l*(x+q)-t - (l*(x+r)-t) = l*(q-r) := by ring
end
end MF25.ChapterSix.InverseNine
end

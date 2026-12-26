import HighCoordinateUniqueness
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

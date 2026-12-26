import LowCandidate
namespace MF01.General
open Polynomial Filter Set
open scoped Topology
open MF01.FourBoundary
noncomputable section
variable {P₀:Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
theorem higher_choice {F:P₀ → P} (hF:CoeffSmooth F) (m:ℕ) (p:P₀) (u d:ℕ → ℕ → ℝ)
    (hf:topPlus u d m (F p))
    (hminor:∀ k,2≤k → k+3≤m → ∃ i j,minor (higherData (F p) m k).A (higherData (F p) m k).B i j≠0) :
    ∃ (i j:ℕ → Fin 3) (b:ℕ → Bool) (V:Set P₀), IsOpen V ∧ p∈V ∧
      (∀ k,2≤k → k+3≤m → V⊆higherValid F m k (b k) (i k) (j k)) ∧
      (∀ k,2≤k → k+3≤m → recoverHigherD (F p) m k (b k) (i k) (j k)=gateD u d k) := by
  classical
  have H (k:ℕ):∃ i j,(2≤k∧k+3≤m) → minor (higherData (F p) m k).A (higherData (F p) m k).B i j≠0 := by
    by_cases h:2≤k∧k+3≤m
    · obtain ⟨i,j,hij⟩:=hminor k h.1 h.2
      exact ⟨i,j,fun _=>hij⟩
    · exact ⟨0,0,fun h'=>False.elim (h h')⟩
  choose i j hij using H
  let b:=fun k=>decide (0<gateE d k)
  let V₀ (l:Fin (m+1)) := if 2≤l.val∧l.val+3≤m then higherValid F m l.val (b l) (i l) (j l) else univ
  let V:=⋂ l:Fin (m+1), V₀ l
  have hs (k:ℕ) (hk:2≤k) (hkm:k+3≤m) :
      gateE d k≠0 ∧ (if b k then 0<gateE d k else gateE d k<0) := by
    obtain ⟨_,_,hB,_⟩:=higherData_exact u d m (F p) hf k hk hkm
    have he:=nonzero_scale_from_minor _ _ _ _ _ (hij k ⟨hk,hkm⟩) hB
    refine ⟨he,?_⟩
    unfold b
    split_ifs with h
    · simpa using h
    · exact lt_of_le_of_ne (by simpa using h) he
  have hp (k:ℕ) (hk:2≤k) (hkm:k+3≤m) : p∈higherValid F m k (b k) (i k) (j k) := by
    obtain ⟨_,_,_,hC⟩:=higherData_exact u d m (F p) hf k hk hkm
    have he:=hs k hk hkm
    refine ⟨hij k ⟨hk,hkm⟩,?_⟩
    rw [recoverScale_exact _ _ _ _ _ _ _ (hij k ⟨hk,hkm⟩) (hC he.1) he.2]
    exact he.1
  refine ⟨i,j,b,V,?_,?_,?_,?_⟩
  · apply isOpen_iInter_of_finite
    intro l
    unfold V₀
    split_ifs
    · exact higherValid_open hF _ _ _ _ _
    · exact isOpen_univ
  · apply mem_iInter.mpr
    intro l
    unfold V₀
    split_ifs with h
    · exact hp l h.1 h.2
    · exact mem_univ _
  · intro k hk hkm q hq
    have h:= mem_iInter.mp hq (⟨k,by omega⟩:Fin (m+1))
    simpa [V₀,hk,hkm] using h
  · intro k hk hkm
    exact recoverHigherD_exact u d m (F p) hf k hk hkm _ _ _ (hij k ⟨hk,hkm⟩) (hs k hk hkm).2

theorem common_candidates {F:P₀ → P} (hF:CoeffSmooth F) (m:ℕ) (hm:3≤m)
    (p:P₀) (u d:ℕ → ℕ → ℝ) (hf:topPlus u d m (F p)) (hg:4≤m → chartGood (lowRaw u d))
    (hminor:∀ k,2≤k → k+3≤m → ∃ i j,minor (higherData (F p) m k).A (higherData (F p) m k).B i j≠0) :
    ∃ (D:P₀ → ℕ → P) (U:Set P₀), IsOpen U ∧ p∈U ∧
      (∀ k n, k+3≤m → ContinuousOn (fun q=>(D q (k+3)).coeff n) U) ∧
      (∀ k,k+3≤m → D p (k+3)=gateD u d k) ∧
      (∀ q∈U,∀ u' d',topPlus u' d' m (F q)  →  ∀ k,k+3≤m → 
        D q (k+3)∈canonicalSpace u' d' (k+1) ∧ (D q (k+3)).coeff 0=0 ∧
        recoverAt m (F q) (k+3)-(recoverAt m (F q) (k+2))^2+(D q (k+3))^2∈canonicalSpace u' d' (k+2)) := by
  obtain ⟨r,U,hU,hpU,hr,hb,hll⟩:=low_open hF m hm p u d hf hg
  obtain ⟨i,j,b,V,hV,hpV,hsub,he⟩:=higher_choice hF m p u d hf hminor
  let D (q:P₀) (l:ℕ):P :=
    if l=3 then lowCandidate3 (r q)
    else if l=4 then lowCandidate4 (F q) m (r q)
    else recoverHigherD (F q) m (l-3) (b (l-3)) (i (l-3)) (j (l-3))
  refine ⟨D,U∩V,hU.inter hV,⟨hpU,hpV⟩,?_,?_,?_⟩
  · intro k n hk
    rcases k with _|_|k
    · simpa [D] using (lowCandidate3_continuousOn hr n).mono inter_subset_left
    · simpa [D] using (lowCandidate4_continuousOn hF m hr n).mono inter_subset_left
    · have hne3:k+1+1+3≠3:=by omega
      have hne4:k+1+1+3≠4:=by omega
      simpa [D,hne3,hne4] using (higherD_continuousOn hF m (k+1+1) (b (k+1+1)) (i (k+1+1)) (j (k+1+1)) n).mono
        (inter_subset_right.trans (hsub _ (by omega) hk))
  · intro k hk
    rcases k with _|_|k
    · simpa [D,hb] using lowCandidate3_base u d
    · simpa [D,hb] using lowCandidate4_base u d m (F p) hf (by omega)
    · have hne3:k+1+1+3≠3:=by omega
      have hne4:k+1+1+3≠4:=by omega
      simpa [D,hne3,hne4] using he (k+1+1) (by omega) hk
  · intro q hq u' d' hq' k hk
    have hl:=hll q hq.1 ⟨u',d',hq'⟩
    rcases k with _|_|k
    · simpa [D] using lowCandidate3_valid u' d' m (F q) hq' hm (r q) hl.1
    · simpa [D] using lowCandidate4_valid u' d' m (F q) hq' (by omega) (r q) (hl.2 (by omega))
    · have hne3:k+1+1+3≠3:=by omega
      have hne4:k+1+1+3≠4:=by omega
      have H:=recoverHigherD_valid u' d' m (F q) hq' (k+1+1) (by omega) hk (b (k+1+1)) (i (k+1+1)) (j (k+1+1)) ((hsub _ (by omega) hk hq.2).1)
      simpa [D,hne3,hne4,higherR,higherFprev] using H
#print axioms higher_choice
#print axioms common_candidates
end
end MF01.General

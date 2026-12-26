import CenteredLocal
namespace MF01.General
open Polynomial Filter Set SignBudget
open scoped Topology
open MF01.FourBoundary
noncomputable section
variable {P₀:Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
theorem rebuiltData_on {F:P₀→P} (hF:CoeffSmooth F) (p:CenteredData) (m:ℕ)
    {a lam:P₀→ℝ} {D:P₀→ℕ→P} {U:Set P₀} (ha:ContinuousOn a U) (hl:ContinuousOn lam U)
    (hD:∀ k n,k+3≤m → ContinuousOn (fun q=>(D q (k+3)).coeff n) U) :
    CenteredOn U (fun q=>rebuiltData p m (a q) (lam q) (F q) (D q)) := by
  refine ⟨ha,continuousOn_const,hl,fun _=>continuousOn_const,?_,?_,?_,fun _ _=>continuousOn_const⟩
  · intro j i
    exact (uTable_smooth hF m j i).continuous.continuousOn
  · intro j i
    simp only [rebuiltData]
    split
    · rename_i hj
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj.1
      rw [add_comm 3 k]
      exact hD k _ (by omega)
    · exact continuousOn_const
  · intro i
    exact hl.mul (hF _).continuous.continuousOn
/-- The full finite simultaneous section in actual compiler data. Output
membership is used only on the identity, not as a continuity premise. -/
theorem centered_local_section {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) (hm:3≤m)
    (q₀:P₀) (p:CenteredData) (hl:p.lambda≠0)
    {a lam:P₀→ℝ} (ha:Continuous a) (hLam:Continuous lam)
    (habase:a q₀=p.a) (hlbase:lam q₀=p.lambda) (hFbase:F q₀=p.unitOutput m)
    (hg:4≤m → chartGood (lowRaw p.u p.d))
    (hminor:∀ k,2≤k → k+3≤m → ∃ i j,minor (higherData (F q₀) m k).A (higherData (F q₀) m k).B i j≠0) :
    ∃ (s:P₀→RawWeights m) (U:Set P₀), IsOpen U ∧ q₀∈U ∧ ContinuousOn s U ∧ s q₀=p.compile m ∧
      (∀ q∈U,lam q≠0 → (∃ u d,topPlus u d m (F q)) →
        (rawPoly m (s q)).comp (X+C (-a q))=C (lam q)*F q) := by
  have hf:topPlus p.u p.d m (F q₀):=hFbase ▸ unitOutput_topPlus p m (by omega) hl
  obtain ⟨D,U,hU,hq,hD,hbase,hvalid⟩:=common_candidates hF m hm q₀ p.u p.d hf hg hminor
  let R:=fun q=>rebuiltData p m (a q) (lam q) (F q) (D q)
  refine ⟨fun q=>(R q).compile m,U,hU,hq,(rebuiltData_on hF p m ha.continuousOn hLam.continuousOn hD).compile m,?_,?_⟩
  · change (R q₀).compile m=_
    simpa [R,habase,hlbase,hFbase] using (rebuiltData_base p m (by omega) hl (D q₀) hbase).compile
  · intro q hq hne h
    obtain ⟨u,d,hf⟩:=h
    have H k hk:=hvalid q hq u d hf k hk
    change (rawPoly m ((R q).compile m)).comp (X+C (-(R q).a))=C (lam q)*F q
    rw [(R q).actual_output m hne]
    exact rebuiltData_output p m (by omega) _ _ _ _ u d hf
      (fun k hk=>(H k hk).1) (fun k hk=>(H k hk).2.1) (fun k hk=>(H k hk).2.2)
#print axioms centered_local_section
end
end MF01.General

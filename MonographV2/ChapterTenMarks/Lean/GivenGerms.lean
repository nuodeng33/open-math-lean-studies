import GermRank
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem germ_rank_35_given (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ),
    (∀ t,IsOpen (U t) ∧ baseR∈U t ∧ H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
    (∀ t, ∀ᶠ y in 𝓝 (targetOf baseR), y∈jointImage u (labels3 t) (U t) ↔ H t y=0) ∧
    rankPattern (fun t => targetWallGrad (H t)) := by
  obtain ⟨U,H,c,ach,germ,nz,eg⟩:=normalized_walls f u fm fr fb ha h0
  refine ⟨U,H,ach,germ,?_,?_⟩
  · intro a b hab
    apply (li_rescale ![projectedNormal u a,projectedNormal u b] _ ![c a,c b]
      (fun i => by fin_cases i <;> apply nz)
      (fun i => by fin_cases i <;> apply eg)).mp
    exact actual_pair_normals f u fr fb ha h0 a b hab
  · intro a b d hab hbd
    have e3 := li_rescale ![projectedNormal u a,projectedNormal u b,projectedNormal u d]
        ![targetWallGrad (H a),targetWallGrad (H b),targetWallGrad (H d)] ![c a,c b,c d]
        (fun i => by fin_cases i <;> apply nz) (fun i => by fin_cases i <;> apply eg)
    rw [← e3]
    constructor
    · intro h
      by_contra he
      exact physical_defect u hab hbd (Bool.eq_false_iff.mpr he) h
    · intro he
      have hsel (g : Fin 35 → Fin 3 → ℝ) : (fun i : Fin 3 => g (![a,b,d] i)) = ![g a,g b,g d] := by
        funext i;fin_cases i <;> rfl
      rw [← hsel];apply lifted_normals f u fr ha h0
      rw [hsel];exact normals_three f fb a b d hab hbd he
#print axioms germ_rank_35_given
end
end Chapter10.WeakJacobian.Paper.Pert

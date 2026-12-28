import WitnessedGerms
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem normal_first (f:Fin 7→ℝ) (fb:∀ i,(rootBox i).holds (f i)) (t:Fin 35):normal f t 0≠0:=by
  have hk:(zr t 0).box.holds (normal f t 0):=normal_ok _ fb _ _
  apply ZBall.excludes_zero hk
  clear hk
  revert t
  decide +kernel
theorem germ_rank_35_witness_axis (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ) (g:Fin 35→Target→Raw45),
    (∀ t, g t (targetOf baseR)=baseR ∧ AnalyticAt ℝ (g t) (targetOf baseR) ∧
      H t=movingNormal (u (label t 2)) ∘ g t ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),g t y∈U t ∧ targetOf (g t y)=y ∧
          movingNormal (u (label t 0)) (g t y)=0 ∧ movingNormal (u (label t 1)) (g t y)=0) ∧
    (∀ t,IsOpen (U t) ∧ baseR∈U t ∧ H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
    (∀ t, ∀ᶠ y in 𝓝 (targetOf baseR), y∈jointImage u (labels3 t) (U t) ↔ H t y=0) ∧
    (∀ t,targetWallGrad (H t) 0≠0) ∧ rankPattern (fun t => targetWallGrad (H t)) := by
  obtain ⟨U,H,c,g,w,ach,germ,nz,eg⟩:=normalized_walls_witness f u fm fr fb ha h0
  refine ⟨U,H,g,w,ach,germ,?_,?_,?_⟩
  · intro t zero
    have hd:=proj_connect f u fr ha h0 t 0
    rw [eg] at hd
    simp [zero] at hd
    exact normal_first f fb t hd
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
#print axioms germ_rank_35_witness_axis
end
end Chapter10.WeakJacobian.Paper.Pert

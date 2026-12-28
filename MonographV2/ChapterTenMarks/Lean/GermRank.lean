import ChamberWallGerms
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem li_rescale {n : ℕ} (v w:Fin n→Fin 3→ℝ) (c:Fin n→ℝ) (hn:∀ i,c i≠0) (he:∀ i,v i=c i • w i) :
    LinearIndependent ℝ v ↔ LinearIndependent ℝ w := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro h g hg j
    have H := h (fun i => g i/c i) (by simp_rw [he,smul_smul,div_mul_cancel₀ _ (hn _)];exact hg) j
    simpa [hn,div_eq_zero_iff] using H
  · intro h g hg j
    simp_rw [he,smul_smul] at hg
    have H:=h (fun i => g i*c i) hg j
    exact (mul_eq_zero.mp H).resolve_right (hn j)
def labels3 (t:Fin 35) : Finset (Fin 7) := {label t 0,label t 1,label t 2}
def rankPattern (z : Fin 35→Fin 3→ℝ) : Prop :=
    (∀ a b:Fin 35, a<b→LinearIndependent ℝ ![z a,z b]) ∧
    ∀ a b c:Fin 35, a<b→b<c→ (LinearIndependent ℝ ![z a,z b,z c] ↔ eligible a b c)
theorem germ_rank_35 : ∃ (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ),
    StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧
    (∀ i,StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
    (∀ t,IsOpen (U t) ∧ baseR∈U t ∧ H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
    (∀ t, ∀ᶠ y in 𝓝 (targetOf baseR), y∈jointImage u (labels3 t) (U t) ↔ H t y=0) ∧
    rankPattern (fun t => targetWallGrad (H t)) := by
  obtain ⟨f,fm,fr,fb⟩:=exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (fr i)
  obtain ⟨U,H,c,ach,germ,nz,eg⟩:=normalized_walls f u fm fr fb ha (fun i => (hb i).start)
  refine ⟨f,u,U,H,fm,fr,hb,ach,germ,?_,?_⟩
  · intro a b hab
    apply (li_rescale ![projectedNormal u a,projectedNormal u b] _ ![c a,c b]
      (fun i => by fin_cases i <;> apply nz)
      (fun i => by fin_cases i <;> apply eg)).mp
    exact actual_pair_normals f u fr fb ha (fun i => (hb i).start) a b hab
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
      rw [← hsel];apply lifted_normals f u fr ha (fun i => (hb i).start)
      rw [hsel];exact normals_three f fb a b d hab hbd he
#print axioms germ_rank_35
end
end Chapter10.WeakJacobian.Paper.Pert

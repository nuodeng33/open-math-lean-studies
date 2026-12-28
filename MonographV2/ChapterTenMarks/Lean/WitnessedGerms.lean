import GermRank
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem normalized_walls_witness (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (hr:∀ i,Example.R true (f i)=0) (hf:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ) (c:Fin 35→ℝ) (g:Fin 35→Target→Raw45),
    (∀ t, g t (targetOf baseR)=baseR ∧ AnalyticAt ℝ (g t) (targetOf baseR) ∧
      H t=movingNormal (u (label t 2)) ∘ g t ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),g t y∈U t ∧ targetOf (g t y)=y ∧
          movingNormal (u (label t 0)) (g t y)=0 ∧ movingNormal (u (label t 1)) (g t y)=0) ∧
    (∀ t, IsOpen (U t) ∧ baseR∈U t ∧ H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
    (∀ t, ∀ᶠ y in 𝓝 (targetOf baseR), y∈jointImage u {label t 0,label t 1,label t 2} (U t) ↔ H t y=0) ∧
    (∀ t,c t≠0) ∧ ∀ t,projectedNormal u t = c t • targetWallGrad (H t) := by
  choose U g Uopen Ubase gc germ using fun t =>
    analytic_pair_germ f u fm hr ha h0 (label t 0) (label t 1) (sorted_labels t).1.ne
  let C (t:Fin 35) := d2 (u (label t 0)) (u (label t 1))
  let H (t:Fin 35) := wall u t (g t)
  have hst (t:Fin 35) : stackMoving (u (label t 0)) (u (label t 1)) ∘ g t =ᶠ[𝓝 (targetOf baseR)] insertTarget :=
    (germ t).mono fun _ h => h.2.1
  have ge (t:Fin 35) : AnalyticAt ℝ (g t) (targetOf baseR) := (germ t).self_of_nhds.1
  have grad (t:Fin 35) : projectedNormal u t = C t • targetWallGrad (H t) := by
    funext q; exact (actual_projected_deriv f u hr fm ha h0 t (g t) (gc t) (ge t).differentiableAt (hst t) q).symm
  refine ⟨U,H,C,g,?_,?_,?_,?_,grad⟩
  · intro t
    refine ⟨gc t,ge t,rfl,?_⟩
    have near:Tendsto (g t) (𝓝 (targetOf baseR)) (𝓝 baseR):=by simpa only [gc] using (ge t).continuousAt.tendsto
    filter_upwards [near.eventually ((Uopen t).mem_nhds (Ubase t)),hst t] with y uy sy
    exact ⟨uy,(stack_eq_insert _ _ _ _).mp sy⟩
  · intro t
    have am:=movingNormal_analytic _ (hr (label t 2)) _ (ha _) (h0 _)
    have a' : AnalyticAt ℝ (movingNormal (u (label t 2))) (g t (targetOf baseR)) := by rw [gc];exact am
    refine ⟨Uopen t,Ubase t,?_,a'.fun_comp (ge t)⟩
    change movingNormal (u (label t 2)) (g t (targetOf baseR))=0
    rw [gc]
    exact pairNormal_flat _
  · intro t
    filter_upwards [germ t] with y hy
    rw [hy.2.2 _ (Finset.mem_insert_self ..) (by simp)]
    have pb:=(stack_eq_insert _ _ _ _).mp hy.2.1
    constructor
    · exact fun he => he _ (by simp)
    · intro h i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hh|hh|hh
      · rw [hh];exact pb.2.1
      · rw [hh];exact pb.2.2
      · rw [hh];exact h
  · intro t zero
    have z := grad t
    rw [zero,zero_smul] at z
    apply notzero f hf t
    funext q
    rw [proj_connect f u hr ha h0 t q,z,Pi.zero_apply,mul_zero]
theorem germ_rank_35_witness (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ) (g:Fin 35→Target→Raw45),
    (∀ t, g t (targetOf baseR)=baseR ∧ AnalyticAt ℝ (g t) (targetOf baseR) ∧
      H t=movingNormal (u (label t 2)) ∘ g t ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),g t y∈U t ∧ targetOf (g t y)=y ∧
          movingNormal (u (label t 0)) (g t y)=0 ∧ movingNormal (u (label t 1)) (g t y)=0) ∧
    (∀ t,IsOpen (U t) ∧ baseR∈U t ∧ H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
    (∀ t, ∀ᶠ y in 𝓝 (targetOf baseR), y∈jointImage u (labels3 t) (U t) ↔ H t y=0) ∧
    rankPattern (fun t => targetWallGrad (H t)) := by
  obtain ⟨U,H,c,g,w,ach,germ,nz,eg⟩:=normalized_walls_witness f u fm fr fb ha h0
  refine ⟨U,H,g,w,ach,germ,?_,?_⟩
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
#print axioms germ_rank_35_witness
end
end Chapter10.WeakJacobian.Paper.Pert

import ActualHypersurface
namespace Perturbed.Chamber
open Perturbed.Five
theorem component (t:Fin 35) : ∃ q:Fin 3, (zr t q).r < |(zr t q).c| := by
  revert t;decide +kernel
theorem notzero (f:Fin 7→ℝ) (hf:∀ i,(rootBox i).holds (f i)) (t:Fin 35) : normal f t ≠ 0 := by
  obtain ⟨q,hq⟩ :=component t
  have h:= ZBall.excludes_zero (u:=zr t q) (normal_ok f hf t q) hq
  intro he
  exact h (congrFun he q)
end Perturbed.Chamber
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
def wall (u:Fin 7→Raw45→ℝ) (t:Fin 35) (g:Target→Raw45) := movingNormal (u (label t 2)) ∘ g
def targetWallGrad (H:Target→ℝ) (q:Fin 3) := fderiv ℝ H (targetOf baseR) (ordinaryDir (cols q 2))
theorem normalized_walls (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (hr:∀ i,Example.R true (f i)=0) (hf:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (H:Fin 35→Target→ℝ) (c:Fin 35→ℝ),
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
  refine ⟨U,H,C,?_,?_,?_,grad⟩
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
end
end Chapter10.WeakJacobian.Paper.Pert

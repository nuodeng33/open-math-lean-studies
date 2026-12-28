module

public import PairB.Crossing
public import PairB.Compact

/-! PAIR-CHARTS. A local real root criterion on the reciprocal chart. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Filter Topology Set ABCCommon Polynomial
noncomputable section

abbrev Plane := ℝ × ℝ

def trial (z : Data) (t r u v c f : ℝ) : Data :=
  (![z.1 0,z.1 1,u,v,-r*t,z.1 5,z.1 6,-z.2.1 3*t],![c,f,r,z.2.1 3],z.2.2)

lemma trial_id {z : Data} (hh : z.1 4 = 0) (hw : z.1 7 = 0) :
    trial z 0 (z.2.1 2) (z.1 2) (z.1 3) (z.2.1 0) (z.2.1 1) = z := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i; fin_cases i <;> simp [trial,hh,hw]
  funext i; fin_cases i <;> rfl

lemma trial_cont (z : Data) {t r u v c f : Plane → ℝ} {a : Plane}
    (ht : ContinuousAt t a) (hr : ContinuousAt r a)
    (hu : ContinuousAt u a) (hv : ContinuousAt v a)
    (hc : ContinuousAt c a) (hf : ContinuousAt f a) :
    ContinuousAt (fun i => trial z (t i) (r i) (u i) (v i) (c i) (f i)) a := by
  unfold trial
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ continuousAt_const)
  all_goals
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop

lemma trial_mem (z : Data) (t r u v c f : ℝ) (ht : 0 < t)
    (h : parallel (x (trial z t r u v c f)) (hom (trial z t r u v c f) 1 t)) :
    trial z t r u v c f ∈ closure realized := by
  apply finiteTrial.mem (b := t⁻¹)
  apply (test_finite ht.ne').mp
  rw [inv_mul_cancel₀ ht.ne']
  refine ⟨?_,?_,h⟩ <;> simp [trial] <;> ring

lemma home_cont {z : Plane → Data} {a : Plane} (h : ContinuousAt z a) :
    ContinuousAt (fun i => hom (z i) 1 i.1 2) a := by
  have hh : Continuous (fun q : Data × ℝ => hom q.1 1 q.2 2) :=
    (continuous_apply _).comp (cont_hom continuous_fst continuous_const continuous_snd)
  exact hh.continuousAt.comp (f := fun i : Plane => (z i,i.1)) (h.prodMk continuous_fst.continuousAt)

lemma root_limit {z : Plane → Data} {g : Plane → ℝ} {a : ℝ}
    (hc : ContinuousAt z (0,a)) (h : Crosses g a)
    (he : ∀ᶠ i in 𝓝 ((0,a) : Plane), ContinuousAt g i ∧
      (0 < i.1 → g i = 0 → z i ∈ closure realized)) :
    z (0,a) ∈ closure realized := by
  rw [← closure_closure (s := realized), Metric.mem_closure_iff]
  intro ε hε
  have ne := he.and (hc.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ,hd,hi⟩ := Metric.mem_nhds_iff.mp ne
  obtain ⟨i,hp,di,hg⟩ := local_root h hd (fun i hi' => (hi hi').1.1)
  obtain ⟨⟨_,hmem⟩,hh⟩ := hi di
  exact ⟨z i,hmem hp hg,by rw [dist_comm];exact hh⟩

end
end MultiplicationBudget.PairB

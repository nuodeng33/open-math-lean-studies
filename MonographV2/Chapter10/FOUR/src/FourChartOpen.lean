import FourChartRoot
open Set Filter
open scoped Topology
namespace MF01.FourBoundary
noncomputable section
abbrev Five := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Four := ℝ × ℝ × ℝ × ℝ
def chart (q : Five) : Four :=
  let s := q.1
  let t := q.2.1
  let e := q.2.2.1
  let F := q.2.2.2.1
  let G := q.2.2.2.2
  (-2*s*t,-2*e*F,-2*e*G,-2*s*t*e^2-2*F*G)
def quadInput (q : Four) : QuadData := (q.1,q.2.2.2,q.2.1*q.2.2.1)
def chartGood (q : Five) : Prop :=
  q.2.2.1≠0 ∧ (q.1*q.2.1≠0 ∨ q.2.2.2.1*q.2.2.2.2≠0)

theorem chart_delta_nonnegative (q : Five) : 0 ≤ delta (quadInput (chart q)) := by
  rcases q with ⟨s,t,e,F,G⟩
  change 0 ≤ (-2*s*t*e^2-2*F*G)^2+2*(-2*s*t)*((-2*e*F)*(-2*e*G))
  rw [show (-2*s*t*e^2-2*F*G)^2+2*(-2*s*t)*((-2*e*F)*(-2*e*G)) = (-2*s*t*e^2+2*F*G)^2 by simpa only [mul_assoc] using chart_discriminant s t e F G]
  positivity

theorem chart_local_section (q : Five) (h : chartGood q) :
    ∃ f : Four → Five, ContinuousAt f (chart q) ∧ f (chart q)=q ∧
      ∀ᶠ q' in 𝓝 (chart q), 0 ≤ delta (quadInput q') → chart (f q')=q' := by
  rcases q with ⟨s,t,e,F,G⟩
  change e≠0 ∧ (s*t≠0 ∨ F*G≠0) at h
  let q0 := chart (s,t,e,F,G)
  have hEa : Qeq (quadInput q0) (e^2) := chart_quadratic s t e F G
  have hNe : (quadInput q0).1≠0 ∨ (quadInput q0).2.2≠0 := by
    rcases h.2 with hst|hfg
    · left
      change -2*s*t≠0
      exact mul_ne_zero (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hst))
        (right_ne_zero_of_mul hst)
    · right
      change (-2*e*F)*(-2*e*G)≠0
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) h.1) (left_ne_zero_of_mul hfg))
        (mul_ne_zero (mul_ne_zero (by norm_num) h.1) (right_ne_zero_of_mul hfg))
  obtain ⟨r,hrC,hrBase,hrEv⟩ := quadratic_local_root _ _ (sq_pos_of_ne_zero h.1) hEa hNe
  have hquad : Continuous quadInput := by unfold quadInput; fun_prop
  let y (p : Four) := r (quadInput p)
  have hyC : ContinuousAt y q0 := hrC.comp hquad.continuousAt
  have hyBase : y q0=e^2 := hrBase
  let E (p : Four) := sqSign e * Real.sqrt (y p)
  have hEC : ContinuousAt E q0 := by
    unfold E
    exact continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hyC)
  have hEBase : E q0 = e := by
    unfold E
    rw [hyBase,Real.sqrt_sq_eq_abs,sqSign_abs]
  have hEne : E q0≠0 := by rw [hEBase]; exact h.1
  let f (p : Four) : Five :=
    ((prodSection s t p.1).1,(prodSection s t p.1).2,E p,-p.2.1/(2*E p),-p.2.2.1/(2*E p))
  have hST : Continuous (fun p : Four => prodSection s t p.1) :=
    (prodSection_continuous s t).comp continuous_fst
  have hF : ContinuousAt (fun p : Four => -p.2.1/(2*E p)) q0 :=
    (by fun_prop : ContinuousAt (fun p : Four => -p.2.1) q0).div
      (continuousAt_const.mul hEC) (mul_ne_zero (by norm_num) hEne)
  have hG : ContinuousAt (fun p : Four => -p.2.2.1/(2*E p)) q0 :=
    (by fun_prop : ContinuousAt (fun p : Four => -p.2.2.1) q0).div
      (continuousAt_const.mul hEC) (mul_ne_zero (by norm_num) hEne)
  have hfc : ContinuousAt f q0 := by
    unfold f
    exact hST.continuousAt.fst.prodMk (hST.continuousAt.snd.prodMk
      (hEC.prodMk (hF.prodMk hG)))
  have hfb : f q0=(s,t,e,F,G) := by
    unfold f
    rw [show q0.1=-2*s*t from rfl,prodSection_base,hEBase]
    change (s,t,e,-(-2*e*F)/(2*e),-(-2*e*G)/(2*e)) = _
    congr <;> field_simp [h.1]
  refine ⟨f,hfc,hfb,?_⟩
  have hev : ∀ᶠ p in 𝓝 q0, 0 < y p ∧ (0 ≤ delta (quadInput p) → Qeq (quadInput p) (y p)) :=
    hquad.continuousAt hrEv
  filter_upwards [hev] with p hp
  intro hdelta
  have hpos := hp.1
  have hQ := hp.2 hdelta
  have hEsq : (E p)^2=y p := by unfold E; rw [mul_pow,sqSign_sq,one_mul,Real.sq_sqrt hpos.le]
  have hE : E p≠0 := by intro he; rw [he,zero_pow (by decide)] at hEsq; linarith
  obtain ⟨a,v,w,z⟩ := p
  have ha := prodSection_right s t a
  change a*(y (a,v,w,z))^2-z*y (a,v,w,z)-v*w/2=0 at hQ
  unfold f chart
  dsimp only
  rw [ha]
  congr
  · field_simp
  · field_simp
  · field_simp
    rw [show (E (a,v,w,z))^4 = (y (a,v,w,z))^2 by rw [← hEsq]; ring,hEsq]
    nlinarith [hQ]

#print axioms chart_delta_nonnegative
#print axioms chart_local_section
end
end MF01.FourBoundary

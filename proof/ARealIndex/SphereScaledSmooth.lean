module

public import ARealIndex.SphereLocalSmooth

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

theorem U_smooth (sg ep : ℝ) (p : ℝ × ℝ) (hs : |p.1*p.2|<1) (hz : near d (p.1^3)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => U d sg ep q.1 q.2) p := by
  obtain ⟨ha,hb⟩ := near_pos d (p.1^3) hz
  have hc : 0<1-(p.1*p.2)^2 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hs
    nlinarith [mul_pos (sub_pos.mpr h2) (show 0<1+p.1*p.2 by linarith)]
  have hcos : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localCos ep (q.1*q.2)) p := by
    unfold localCos
    have hh := (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 1-(q.1*q.2)^2) p).sqrt hc.ne'
    fun_prop
  have ha' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => alpha d (q.1^3)) p := by
    unfold alpha
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1-eta d*(q.1^3)^2)/2) p).sqrt ha.ne'
  have hb' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => beta0 d (q.1^3)) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1+eta d*(q.1^3)^2)/2) p).sqrt hb.ne'
  unfold U localU normU invU
  fun_prop

theorem W_smooth (sg ep : ℝ) (p : ℝ × ℝ) (hs : |p.1*p.2|<1) (hz : near d (p.1^3)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => W d sg ep q.1 q.2) p := by
  obtain ⟨ha,hb⟩ := near_pos d (p.1^3) hz
  have hc : 0<1-(p.1*p.2)^2 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hs
    nlinarith [mul_pos (sub_pos.mpr h2) (show 0<1+p.1*p.2 by linarith)]
  have hcos : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localCos ep (q.1*q.2)) p := by
    unfold localCos
    have hh := (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 1-(q.1*q.2)^2) p).sqrt hc.ne'
    fun_prop
  have ha' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => alpha d (q.1^3)) p := by
    unfold alpha
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1-eta d*(q.1^3)^2)/2) p).sqrt ha.ne'
  have hb' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => beta0 d (q.1^3)) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1+eta d*(q.1^3)^2)/2) p).sqrt hb.ne'
  unfold W localW normW invW
  split <;> fun_prop

theorem Q_smooth (p : ℝ × ℝ) (hz : near d (p.1^3)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Q d q.1 q.2) p := by
  obtain ⟨_,hb⟩ := near_pos d (p.1^3) hz
  have hb' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => beta0 d (q.1^3)) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1+eta d*(q.1^3)^2)/2) p).sqrt hb.ne'
  unfold Q beta
  fun_prop

set_option maxRecDepth 4096 in
theorem scaledSphereU_smooth (sg ep : ℝ) (p : ℝ × ℝ)
    (hs : |p.1*p.2|<1) (hz : near d (p.1^3)) (hu : U d sg ep p.1 p.2≠0) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => scaledSphereU d sg ep q.1 q.2) p := by
  have hU := U_smooth d sg ep p hs hz
  have hQ := Q_smooth d p hz
  have hden : 2*U d sg ep p.1 p.2≠0 := mul_ne_zero (by norm_num) hu
  have hW : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Wtilde d sg ep q.1 q.2) p := by
    unfold Wtilde
    fun_prop (disch := assumption)
  unfold scaledSphereU Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem scaledSphereW_smooth (sg ep : ℝ) (p : ℝ × ℝ)
    (hs : |p.1*p.2|<1) (hz : near d (p.1^3)) (hw : W d sg ep p.1 p.2≠0) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => scaledSphereW d sg ep q.1 q.2) p := by
  have hW := W_smooth d sg ep p hs hz
  have hQ := Q_smooth d p hz
  have hden : 2*W d sg ep p.1 p.2≠0 := mul_ne_zero (by norm_num) hw
  have hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Utilde d sg ep q.1 q.2) p := by
    unfold Utilde
    fun_prop (disch := assumption)
  unfold scaledSphereW Input.cubic Input.quadratic Input.linear
  fun_prop

end
end MultiplicationBudget.ARealIndex.Sphere

module

public import ARealIndex.SphereSmooth

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Filter Topology
noncomputable section
variable (d : Input ℝ)

theorem localF_smooth (sg ep : ℝ) (p : ℝ × ℝ) (hs : |p.1|<1) (hz : near d p.2) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localF d sg ep q.1 q.2) p := by
  obtain ⟨ha,hb⟩ := near_pos d p.2 hz
  have hc : 0<1-p.1^2 := by
    obtain ⟨h1,h2⟩ := abs_lt.mp hs
    nlinarith [mul_pos (sub_pos.mpr h2) (show 0<1+p.1 by linarith)]
  have hcos : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localCos ep q.1) p := by
    unfold localCos
    have hh := (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => 1-q.1^2) p).sqrt hc.ne'
    fun_prop
  have ha' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => alpha d q.2) p := by
    unfold alpha
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1-eta d*q.2^2)/2) p).sqrt ha.ne'
  have hb' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => beta0 d q.2) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1+eta d*q.2^2)/2) p).sqrt hb.ne'
  have hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localU d sg ep q.1 q.2) p := by
    unfold localU normU invU
    fun_prop
  have hw : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => localW d sg ep q.1 q.2) p := by
    unfold localW normW invW
    split <;> fun_prop
  have hl : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => normL d q.1 q.2) p := by
    unfold normL beta
    fun_prop
  unfold localF Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

end
end MultiplicationBudget.ARealIndex.Sphere

module

public import ARealIndexLocal.Planarize
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Set Filter Topology
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

theorem rad2_smooth (p : ℝ × ℝ) (hp : 0<rad2 p) : ContDiffAt ℝ 2 rad2 p := by
  have h0 : p.1^2+p.2^2≠0 := by rw [←rad2_sq]; positivity
  unfold rad2
  exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1^2+q.2^2) p).sqrt h0

theorem diskBack_smooth (η σ : ℝ) (hη : η<0) (p : ℝ × ℝ) :
    ContDiffAt ℝ 2 (diskBack η σ) p := by
  have h0 : p.1^2+p.2^2-η≠0 := ne_of_gt (by nlinarith [sq_nonneg p.1,sq_nonneg p.2])
  have hs := (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1^2+q.2^2-η) p).sqrt h0
  unfold diskBack
  fun_prop

theorem ringBack_smooth (η m : ℝ) (hη : 0<η) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    ContDiffAt ℝ 2 (ringBack η m) p := by
  have hrad := rad2_smooth p hp
  have hh : (rad2 p-m)^2+η≠0 := ne_of_gt (by positivity)
  have hs := (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (rad2 q-m)^2+η) p).sqrt hh
  unfold ringBack
  dsimp only
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.sqrt ((rad2 q-m)^2+η)*q.1) p := by fun_prop
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.sqrt ((rad2 q-m)^2+η)*q.2) p := by fun_prop
  exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => rad2 q-m) p).prodMk
    ((h1.div hrad hp.ne').prodMk (h2.div hrad hp.ne'))

theorem ringTo_smooth (m : ℝ) (p : ℝ × ℝ × ℝ) (hp : 0<rad2 p.2) :
    ContDiffAt ℝ 2 (ringTo m) p := by
  have hrad := (rad2_smooth p.2 hp).comp p (by fun_prop : ContDiffAt ℝ 2 Prod.snd p)
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ => (m+q.1)*q.2.1) p := by fun_prop
  have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ => (m+q.1)*q.2.2) p := by fun_prop
  exact (h1.div hrad hp.ne').prodMk (h2.div hrad hp.ne')

end
end MultiplicationBudget.ARealIndexLocal

module
public import StructureCompetition.Physical45.FiveFactors
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
private def targetArm (k v : ℝ) (n : ℕ) := quintic k n+v*(sextic k n-quintic k n)
private theorem line_readout {k v : ℝ} {d : Thirteen} (hk : k^3=alpha5)
  (a : arm (shared5 k) d v 4=targetArm k v 4)
  (b : arm (shared5 k) d v 15=targetArm k v 15)
  (c : arm (shared5 k) d v 27=targetArm k v 27)
  (e : arm (shared5 k) d v 38=targetArm k v 38) :
 d 0=31/100+(-2/5)*v := by
 let w := shared5 k
 let E : ℝ := -2*k*(w 3)+k*(w 4)+(w 1)*(w 3)+(w 6)-2*(w 1)*(w 4)
 have q : (3978682898779772035456151287311/1068117688681548947311440448326200:ℝ)*(40*v+100*(d 0)-31)=0 := by
  rw [arm_4] at a
  rw [arm_15] at b
  rw [arm_27] at c
  rw [arm_38] at e
  norm_num [targetArm,sextic,quintic,shared5] at a b c e
  unfold alpha5 at hk
  linear_combination (norm := (dsimp [E,w,shared5];ring_nf;rw [hk];ring)) e - (w 1)*c - (w 4)*b - E*a
 linarith
/-- Real marked arms in the five-simple-target fiber must lie on the one specified
line. This follows from the cubic-layer physical row, not from ansatz choice. -/
theorem Incidence.five_line {z : Marks45.Chart} (h : Incidence z fiveTarget) {v : ℝ} (hv : root z v) :
 interpolate z v 0 = (31/100)+(-2/5)*v := by
 have a (n : ℕ) (hn : n<48) : arm (shared5 (z.1 0)) (interpolate z v) v n = targetArm (z.1 0) v n :=
   (congrArg (fun s => arm s (interpolate z v) v n) h.shared.symm).trans (h.five_arm hv n hn)
 exact line_readout h.k (a 4 (by decide)) (a 15 (by decide)) (a 27 (by decide)) (a 38 (by decide))
#print axioms Incidence.five_line
end
end StructureCompetition.Physical45.Radial


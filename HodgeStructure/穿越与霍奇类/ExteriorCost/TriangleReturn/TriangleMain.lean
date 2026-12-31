import TriangleFirst

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] {c u : I → ℝ} {d : I → I → ℝ} {E : Cube I}
  {a b U D W r : ℝ}

theorem Names.massFloor (h : Names c u d E b U D W) :
    -a*(r^2+2*U^2+D^2)-b*(U^2+2*D^2+W^2) ≤
      rowMass (adjoin (-a) c) (resid r u d E) := by
  have hc : ∀ i, -b ≤ c i := fun i => (abs_le.mp (h.bound i)).1
  have hh := wtFloor hc (fun i => mass (resid r u d E (some i))) (fun i => mass_nn _)
  rw [rowTotal,h.vu,h.md,h.ew] at hh
  rw [rowMass,Fintype.sum_option,headMass,h.vu,h.md]
  simp only [adjoin]
  linarith

theorem forceCone (ha : a < 1) (hba : b ≤ a) (ha0 : 0 ≤ a) :
    0 < (1-a)^2 - (1-a^2)*b + (1+2*a-b)*b^2 := by
  have h0 := mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg b)
  have h1 := mul_nonneg (show 0 ≤ 1+a by linarith) (sq_nonneg (b-(1-a)/2))
  have h2 := mul_pos (show 0 < 3-a by linarith) (sq_pos_of_pos (sub_pos.mpr ha))
  linarith

theorem forcePositive (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1)
    (hcost : 1+3*(a^2+b^2)+(r^2+3*U^2+3*D^2+W^2) ≤ 4)
    (hz : r^2 ≤ 3*D^2+2*W^2) :
    0 < 1+(a^2+b^2)+2*((-a)^3-b^3)+
            (-a*(r^2+2*U^2+D^2)-b*(U^2+2*D^2+W^2)) := by
  have h0 := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2*a+b by linarith)
  have h1 := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hba)
  linarith [forceCone ha1 hba ha]

variable [DecidableEq I]

theorem Names.negativeHead (h : Names c u d E b U D W)
    (ha : 0 ≤ a) (hba : b ≤ a) (ha1 : a < 1)
    (hcost : energy (column (adjoin (-a) c) (resid r u d E)) ≤ 4)
    (hz : graph (column (adjoin (-a) c) (resid r u d E)) (some none)=0) :
    0 < graph (column (adjoin (-a) c) (resid r u d E)) none := by
  rw [normColumn,normAdjoin,even_two.neg_pow,h.cb,normResid,h.vu,h.md,h.ew] at hcost
  rw [graphHead,normAdjoin,even_two.neg_pow,h.cb,cubicAdjoin]
  have hh := cubicFloor (show ∀ i, -b ≤ c i from fun i => (abs_le.mp (h.bound i)).1)
  rw [h.cb] at hh
  have hk := h.secondBound ha hba hz
  have hg := forcePositive ha h.hb hba ha1 hcost hk
  linarith [h.massFloor (a:=a) (r:=r)]

end TriangleReturn

module

public import StructureCompetition.PencilSelection.ParallelData

/-!
# The limiting midpoint equation and its nonzero slope

PARALLEL-REPAIR.md (4)–(6). Both vector entries and the vertical
coordinate use the same factor of one half as in the finite chart.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.eta (D : Chart) :=
  crossPair D.beta D.linear.b - crossTerm D.beta*D.linear.p - D.linear.w

def Chart.k (D : Chart) (P : Prefix) := D.linear.z + D.eta • P.displacement

def Chart.lam (D : Chart) (P : Prefix) := cLeft D.linear.b D.beta (D.k P)
def Chart.theta (D : Chart) (P : Prefix) := cRight D.linear.b D.beta (D.k P)

structure GoodInfinity (D : Chart) (P : Prefix) : Prop where
  det : wedge D.linear.b D.beta ≠ 0
  ne : D.lam P ≠ D.r

def Chart.midSlope (D : Chart) (P : Prefix) := P.h*(D.lam P-D.r)^2

def Chart.midConstant (D : Chart) (P : Prefix) :=
  D.eta - P.h/2*(D.linear.p*(D.lam P)^2+2*D.lam P*D.theta P)

def Chart.midpoint (D : Chart) (P : Prefix) :=
  -(D.midConstant P)/D.midSlope P

variable (D : Chart) (P : Prefix)

theorem offset_zero (M N : Entry) : M.offset N 0 = M := by
  simp [Entry.offset]

theorem mean_zero (m : ℝ) : D.mean P m 0 = D.top P := by
  rw [Chart.mean,zero_pow (by decide : (2:ℕ) ≠ 0),offset_zero]

theorem gapD_zero (m : ℝ) :
    D.gapD P m 0 = D.eta + m*P.h*D.r^2 := by
  simp only [Chart.gapD,gapChange,mean_zero,neg_zero,Chart.change,
    Entry.offset,Chart.top,Chart.eta,crossTerm,crossPair,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem rhs_zero (hh : P.h ≠ 0) (m : ℝ) :
    D.sideRhs P m 0 = D.k P+(2*m*D.r) • D.beta := by
  rw [Chart.sideRhs,gapD_zero,Chart.k,Chart.change]
  simp only [Entry.offset,Chart.top,← displacement_mul P hh]
  module

theorem det_zero (m : ℝ) :
    wedge (D.change P m).b (D.mean P m 0).b = wedge D.linear.b D.beta := by
  rw [mean_zero]
  simp only [Chart.change,Chart.top,Entry.offset,wedge,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {D P}

theorem GoodInfinity.moving_det (h : GoodInfinity D P) (m : ℝ) :
    wedge (D.change P m).b (D.mean P m 0).b ≠ 0 := by
  rw [det_zero]
  exact h.det

theorem GoodInfinity.assemble (h : GoodInfinity D P) (hh : P.h ≠ 0) (m : ℝ) :
    D.sideRhs P m 0 =
      D.lam P • (D.change P m).b + (2*m*(D.r-D.lam P)+D.theta P) • (D.mean P m 0).b := by
  rw [rhs_zero D P hh,mean_zero]
  have he : D.k P = D.lam P • D.linear.b + D.theta P • D.beta :=
    (solve_pair h.det _).symm
  rw [he]
  simp only [Chart.change,Entry.offset,Chart.top]
  module

theorem GoodInfinity.middle (h : GoodInfinity D P) (hh : P.h ≠ 0) (m : ℝ) :
    D.middle P m 0 = D.lam P := by
  rw [Chart.middle,h.assemble hh,left_pair (h.moving_det m)]

theorem GoodInfinity.twist (h : GoodInfinity D P) (hh : P.h ≠ 0) (m : ℝ) :
    D.twist P m 0 = 2*m*(D.r-D.lam P)+D.theta P := by
  rw [Chart.twist,h.assemble hh,right_pair (h.moving_det m)]

theorem GoodInfinity.midSlope_ne (h : GoodInfinity D P) (hh : P.h ≠ 0) :
    D.midSlope P ≠ 0 :=
  mul_ne_zero hh (pow_ne_zero _ (sub_ne_zero.mpr h.ne))

theorem GoodInfinity.affine (h : GoodInfinity D P) (hh : P.h ≠ 0) (m : ℝ) :
    D.lastEquation P m 0 = D.midSlope P*m+D.midConstant P := by
  simp only [Chart.lastEquation,gapD_zero,h.middle hh,h.twist hh,mean_zero,
    Chart.midConstant,Chart.midSlope,Chart.change,Entry.offset,Chart.top]
  ring

end
end StructureCompetition.PencilSelection

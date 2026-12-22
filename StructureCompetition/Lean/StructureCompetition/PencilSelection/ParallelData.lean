module

public import StructureCompetition.PencilSelection.Finite

/-!
# The symmetric pair at the direction of the lower factor

PARALLEL-REPAIR.md (2)–(5). Work with the mean and divided
difference of the two scaled square vectors. The divided difference
of the rational term is regularized without a division by w.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def crossPair (a b : Pair) := a.1*b.2+a.2*b.1
def Entry.offset (M N : Entry) (w : ℝ) : Entry :=
  ⟨M.p+w*N.p,M.b+w • N.b,M.z+w • N.z,M.w+w*N.w⟩

def Chart.mean (D : Chart) (P : Prefix) (m w : ℝ) :=
  (D.top P).offset (D.fiber P m) (w^2)

def Chart.change (D : Chart) (P : Prefix) (m : ℝ) :=
  D.linear.offset (D.top P) (2*m)

def Chart.atPlus (D : Chart) (P : Prefix) (m w : ℝ) :=
  (D.mean P m w).offset (D.change P m) w

def Chart.atMinus (D : Chart) (P : Prefix) (m w : ℝ) :=
  (D.mean P m w).offset (D.change P m) (-w)

def gapChange (M N : Entry) (w : ℝ) : ℝ :=
  let A := M.offset N w
  let B := M.offset N (-w)
  (crossPair M.b N.b - (crossTerm A.b/A.p + crossTerm B.b/B.p)/2*N.p)/M.p - N.w

def Chart.gapD (D : Chart) (P : Prefix) (m w : ℝ) :=
  gapChange (D.mean P m w) (D.change P m) w

def Chart.sideRhs (D : Chart) (P : Prefix) (m w : ℝ) :=
  (D.change P m).z + D.gapD P m w • P.displacement

def Chart.middle (D : Chart) (P : Prefix) (m w : ℝ) :=
  cLeft (D.change P m).b (D.mean P m w).b (D.sideRhs P m w)

def Chart.twist (D : Chart) (P : Prefix) (m w : ℝ) :=
  cRight (D.change P m).b (D.mean P m w).b (D.sideRhs P m w)

def Chart.lastEquation (D : Chart) (P : Prefix) (m w : ℝ) :=
  let a := D.middle P m w
  let b := D.twist P m w
  D.gapD P m w - P.h/2*((D.change P m).p*(a^2+w^2*b^2) + 2*(D.mean P m w).p*a*b)

variable {M N : Entry} {w : ℝ}

theorem gap_difference (hm : M.p ≠ 0) (ha : (M.offset N w).p ≠ 0)
    (hb : (M.offset N (-w)).p ≠ 0) :
    (M.offset N w).gap-(M.offset N (-w)).gap = 2*w*gapChange M N w := by
  let x := crossTerm (M.offset N w).b/(M.offset N w).p
  let y := crossTerm (M.offset N (-w)).b/(M.offset N (-w)).p
  have hx : x*(M.p+w*N.p) = crossTerm (M.offset N w).b := div_mul_cancel₀ _ ha
  have hy : y*(M.p+-w*N.p) = crossTerm (M.offset N (-w)).b := div_mul_cancel₀ _ hb
  have he : x*(M.p+w*N.p)-y*(M.p+-w*N.p) = 2*w*crossPair M.b N.b := by
    rw [hx,hy]
    simp only [crossTerm,crossPair,Entry.offset,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change x-(M.w+w*N.w)-(y-(M.w+-w*N.w)) =
    2*w*((crossPair M.b N.b-(x+y)/2*N.p)/M.p-N.w)
  field_simp
  linear_combination he

theorem line_difference (P : Prefix) (a b : ℝ) (hm : M.p ≠ 0)
    (ha : (M.offset N w).p ≠ 0) (hb : (M.offset N (-w)).p ≠ 0)
    (hs : a • N.b + b • M.b = N.z + gapChange M N w • P.displacement) :
    (M.offset N w).line P (a+w*b) = (M.offset N (-w)).line P (a-w*b) := by
  have hg : (M.offset N w).gap = 2*w*gapChange M N w + (M.offset N (-w)).gap :=
    sub_eq_iff_eq_add.mp (gap_difference hm ha hb)
  rw [Entry.line,Entry.line,hg]
  have hz : N.z = a • N.b + b • M.b - gapChange M N w • P.displacement :=
    (eq_sub_of_add_eq hs.symm)
  simp only [Entry.offset]
  rw [hz]
  module

theorem height_difference (P : Prefix) (a b : ℝ) (hm : M.p ≠ 0)
    (ha : (M.offset N w).p ≠ 0) (hb : (M.offset N (-w)).p ≠ 0)
    (hs : gapChange M N w - P.h/2*(N.p*(a^2+w^2*b^2)+2*M.p*a*b) = 0) :
    (M.offset N w).height P (a+w*b) = (M.offset N (-w)).height P (a-w*b) := by
  rw [Entry.height,Entry.height]
  have hg := gap_difference hm ha hb
  change (M.offset N w).gap-P.h/2*(M.p+w*N.p)*(a+w*b)^2 =
    (M.offset N (-w)).gap-P.h/2*(M.p+-w*N.p)*(a-w*b)^2
  linear_combination hg + 2*w*hs

end
end StructureCompetition.PencilSelection

module

public import StructureCompetition.PencilSelection.ParallelLimit

/-!
# Undoing the symmetric rescaling

An equality in the scaled square coordinates gives exactly the
same low polynomial adjustment at m+1/w and m−1/w. The original
lower factor is unchanged.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Entry.scale (E : Entry) (r : ℝ) : Entry := ⟨r*E.p,r • E.b,r • E.z,r*E.w⟩

lemma Entry.scaled_positive {E : Entry} {r : ℝ} (hr : 0 ≤ r) (hp : 0 < (E.scale r).p) :
    0 < E.p := pos_of_mul_pos_right hp hr

theorem Entry.scale_gap {r : ℝ} (hr : r ≠ 0) (E : Entry) :
    (E.scale r).gap = r*E.gap := by
  simp only [Entry.scale,Entry.gap,crossTerm,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show r*E.b.1*(r*E.b.2) = r*(r*(E.b.1*E.b.2)) by ring,
    mul_div_mul_left _ _ hr,mul_sub,mul_div_assoc]

theorem Entry.scale_error {r : ℝ} (hr : r ≠ 0) (E : Entry) (P : Prefix) (s : ℝ) :
    (E.scale r).error P s = C r*E.error P s := by
  rw [Entry.error,Entry.error,← correct_scale]
  congr 1
  · rw [Entry.line,Entry.line,Entry.scale_gap hr]
    simp only [Entry.scale]
    module
  rw [Entry.height,Entry.height,Entry.scale_gap hr]
  simp only [Entry.scale]
  ring

variable (D : Chart) (P : Prefix) (m : ℝ) {w : ℝ}

lemma symmetric_vec (x y z : Pair) (hw : w ≠ 0) :
    z+w^2 • (x+m • y+m^2 • z)+w • (y+(2*m) • z) =
      w^2 • (x+(m+1/w) • y+(m+1/w)^2 • z) := by
  rw [smul_add (w^2) (x+(m+1/w) • y),smul_add (w^2) x ( (m+1/w) • y),
    smul_smul (w^2) (m+1/w),smul_smul (w^2) ((m+1/w)^2),
    show w^2*(m+1/w) = w^2*m+w by field_simp,
    show w^2*(m+1/w)^2 = w^2*m^2+2*m*w+1 by field_simp; ring]
  module

theorem plus_scale (hw : w ≠ 0) :
    D.atPlus P m w = (D.fiber P (m+1/w)).scale (w^2) := by
  simp only [Chart.atPlus,Chart.mean,Chart.change,Entry.offset,Chart.fiber,combineRows,Entry.scale]
  congr 1
  · field_simp; ring
  · exact symmetric_vec _ _ _ _ hw
  · exact symmetric_vec _ _ _ _ hw
  field_simp
  ring

theorem minus_scale (hw : w ≠ 0) :
    D.atMinus P m w = (D.fiber P (m-1/w)).scale (w^2) := by
  have he := plus_scale D P m (neg_ne_zero.mpr hw)
  simpa only [Chart.atPlus,Chart.atMinus,Chart.mean,neg_sq,div_neg_eq_neg_div,
    sub_eq_add_neg] using he

structure ParallelGuard (D : Chart) (P : Prefix) (m w : ℝ) : Prop where
  mean : 0 < (D.mean P m w).p
  plus : 0 < (D.atPlus P m w).p
  minus : 0 < (D.atMinus P m w).p
  det : wedge (D.change P m).b (D.mean P m w).b ≠ 0

def Chart.sPlus (D : Chart) (P : Prefix) (m w : ℝ) := D.middle P m w+w*D.twist P m w
def Chart.sMinus (D : Chart) (P : Prefix) (m w : ℝ) := D.middle P m w-w*D.twist P m w

variable {D P m}

theorem ParallelGuard.same (h : ParallelGuard D P m w) (he : D.lastEquation P m w = 0) :
    (D.atPlus P m w).error P (D.sPlus P m w) =
      (D.atMinus P m w).error P (D.sMinus P m w) := by
  have hs := solve_pair h.det (D.sideRhs P m w)
  exact congrArg₂ (correct P)
    (line_difference P (D.middle P m w) (D.twist P m w) h.mean.ne' h.plus.ne' h.minus.ne' hs)
    (height_difference P (D.middle P m w) (D.twist P m w) h.mean.ne' h.plus.ne' h.minus.ne' he)

theorem ParallelGuard.complete {F G : ℝ[X]} (h : ParallelGuard D P m w)
    (he : D.lastEquation P m w = 0) (hw : w ≠ 0)
    (hh : P.h ≠ 0) (hr : Realizes P F G D) :
    ∃ d ∈ P.D, mark P (F+d) G (m+1/w) ∧ mark P (F+d) G (m-1/w) := by
  have ha := h.plus
  have hb := h.minus
  have hs := h.same he
  rw [plus_scale D P m hw] at ha hs
  rw [minus_scale D P m hw] at hb hs
  rw [Entry.scale_error (pow_ne_zero _ hw),Entry.scale_error (pow_ne_zero _ hw)] at hs
  have hz := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ hw)) hs
  refine ⟨_,error_mem _ _ _,repaired P hh (Entry.scaled_positive (sq_nonneg _) ha)
    (D.sPlus P m w) (hr _),?_⟩
  rw [hz]
  exact repaired P hh (Entry.scaled_positive (sq_nonneg _) hb) _ (hr _)

end
end StructureCompetition.PencilSelection

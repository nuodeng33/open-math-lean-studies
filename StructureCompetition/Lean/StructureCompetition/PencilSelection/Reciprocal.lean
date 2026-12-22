module

public import StructureCompetition.PencilSelection.Realization

/-!
# Regularizing the second mark at reciprocal position zero

TWO-MARK-PROJECTION.md §§1–2. The reciprocal coordinates below
stay in the original pencil, so the shift enters only in the two
position differences. All removable singularities at zero are
eliminated by polynomial identities.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Chart.tail (D : Chart) (y : ℝ) : Entry :=
  ⟨D.linear.p+y*D.base.p,D.linear.b+y • D.base.b,
    D.linear.z+y • D.base.z,D.linear.w+y*D.base.w⟩

def Chart.edgeGap (D : Chart) (P : Prefix) (y : ℝ) : ℝ :=
  let h := D.tail y
  (D.beta.1*h.b.2 + D.beta.2*h.b.1 + y*crossTerm h.b - crossTerm D.beta*h.p) /
    (D.rev P y).p - h.w

def Chart.edgeLine (D : Chart) (P : Prefix) (y : ℝ) : Pair :=
  D.r • (D.tail y).b - (D.tail y).z - D.edgeGap P y • P.displacement

def Chart.edgeHeight (D : Chart) (P : Prefix) (y : ℝ) : ℝ :=
  D.edgeGap P y - P.h/2 * D.r^2 * (D.tail y).p

variable (D : Chart) (P : Prefix) {y : ℝ}

theorem reverse_at_zero : D.rev P 0 = D.top P := by
  simp [Chart.rev,combineRows]

theorem reverse_tail (y : ℝ) :
    D.rev P y = ⟨1+y*(D.tail y).p,D.beta+y • (D.tail y).b,
      (D.top P).z+y • (D.tail y).z,(D.top P).w+y*(D.tail y).w⟩ := by
  simp only [Chart.rev,combineRows,Chart.tail,Chart.top]
  congr 1
  · ring
  · module
  · module
  ring

theorem reverse_gap (hy : (D.rev P y).p ≠ 0) :
    (D.rev P y).gap = P.h/2*D.r^2 + y*D.edgeGap P y := by
  simp only [Entry.gap,Chart.edgeGap,reverse_tail,Chart.top,crossTerm,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  field_simp
  ring

theorem displacement_mul (hh : P.h ≠ 0) : P.h • P.displacement = P.drops := by
  ext <;> simp only [Prefix.drops,Prefix.displacement,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp

theorem reverse_line (hh : P.h ≠ 0) (hy : (D.rev P y).p ≠ 0) (s : ℝ) :
    (D.rev P y).line P (D.r+s) = s • (D.rev P y).b + y • D.edgeLine P y := by
  rw [Entry.line,reverse_gap D P hy,reverse_tail,Chart.edgeLine]
  simp only [Chart.top,← displacement_mul P hh]
  module

theorem reverse_height (hy : (D.rev P y).p ≠ 0) (s : ℝ) :
    (D.rev P y).height P (D.r+s) =
      y*D.edgeHeight P y - P.h/2*(D.rev P y).p*(2*D.r*s+s^2) := by
  rw [Entry.height,reverse_gap D P hy,reverse_tail,Chart.edgeHeight]
  simp only
  ring

theorem reverse_eval (hy : y ≠ 0) :
    D.rev P y = ⟨y^2*(D.fiber P (1/y)).p,y^2 • (D.fiber P (1/y)).b,
      y^2 • (D.fiber P (1/y)).z,y^2*(D.fiber P (1/y)).w⟩ := by
  simp only [Chart.rev,Chart.fiber,combineRows]
  congr 1
  · field_simp
    ring
  · rw [smul_add,smul_add,smul_smul,smul_smul,
      show y^2*(1/y) = y by field_simp,show y^2*(1/y)^2 = 1 by field_simp,one_smul]
    abel
  · rw [smul_add,smul_add,smul_smul,smul_smul,
      show y^2*(1/y) = y by field_simp,show y^2*(1/y)^2 = 1 by field_simp,one_smul]
    abel
  field_simp
  ring

theorem reverse_positive (hy : y ≠ 0) (hp : 0 < (D.rev P y).p) :
    0 < (D.fiber P (1/y)).p := by
  rw [reverse_eval D P hy] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg y)

theorem gap_scale (hy : y ≠ 0) (hp : 0 < (D.rev P y).p) :
    (D.rev P y).gap = y^2*(D.fiber P (1/y)).gap := by
  have hi := reverse_positive D P hy hp
  rw [reverse_eval D P hy]
  simp only [Entry.gap,crossTerm,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem reverse_line_scale (hy : y ≠ 0) (hp : 0 < (D.rev P y).p) (s : ℝ) :
    (D.rev P y).line P s = y^2 • (D.fiber P (1/y)).line P s := by
  rw [Entry.line,gap_scale D P hy hp,reverse_eval D P hy,Entry.line]
  simp only
  module

theorem reverse_height_scale (hy : y ≠ 0) (hp : 0 < (D.rev P y).p) (s : ℝ) :
    (D.rev P y).height P s = y^2*(D.fiber P (1/y)).height P s := by
  rw [Entry.height,gap_scale D P hy hp,reverse_eval D P hy,Entry.height]
  simp only
  ring

end
end StructureCompetition.PencilSelection

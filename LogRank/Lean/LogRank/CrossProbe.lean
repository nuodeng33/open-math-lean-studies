module

public import LogRank.CrossNormalize

/-! A rectangular contraction on one slot, stacked across all matrix columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


open Angle

def sectionAt (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) : Matrix Z H ℝ :=
  Matrix.of fun z h => ∑ l, Q z (h,l) * w l

theorem section_test (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) (v : H → ℝ) :
    test Q (tens v w) = test (sectionAt Q w) v := by
  have he : Q *ᵥ tens v w = sectionAt Q w *ᵥ v := by
    ext z
    simp only [mulVec,dotProduct,sectionAt,tens,of_apply,Finset.sum_mul,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [test,test,he]

theorem tens_sq (v : H → ℝ) (w : L → ℝ) :
    tens v w ⬝ᵥ tens v w = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  rw [dotProduct,dotProduct,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  unfold tens
  ring

theorem Contractive.sectionAt (h : Contractive Q) {w : L → ℝ} (hw : w ⬝ᵥ w = 1) :
    Contractive (Moment.sectionAt Q w) := by
  intro v
  rw [← section_test]
  apply (h _).trans
  rw [tens_sq,hw,mul_one]

theorem probe_mass (Q : Matrix Z (H × L) ℝ) (M : Matrix H I ℝ) (w : L → ℝ) :
    probe Q M w = mass (sectionAt Q w * M) := by
  rw [probe,← mass_trans,mass_sum]
  simp only [section_test]
  simp only [test,mulVec,dotProduct,Matrix.mul_apply,
    transpose_apply,col_apply,sq]

open scoped Classical in
def stack (D : Matrix Z H ℝ) (I : Type) : Matrix (Z × I) (H × I) ℝ :=
  Matrix.of fun a b => if a.2 = b.2 then D a.1 b.1 else 0

theorem stack_test (D : Matrix Z H ℝ) (v : H × I → ℝ) :
    test (stack D I) v = ∑ j, test D (fun i => v (i,j)) := by
  classical
  simp [test,stack,dotProduct,mulVec,Fintype.sum_prod_type,ite_mul]
  rw [sum_comm]

theorem Contractive.stack {D : Matrix Z H ℝ} (h : Contractive D) (I : Type) [Fintype I] :
    Contractive (Moment.stack D I) := by
  intro v
  rw [stack_test]
  apply (sum_le_sum (s := univ) fun j _ => h (fun i => v (i,j))).trans
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

theorem test_probe (Q : Matrix Z (H × L) ℝ) (M : Matrix H I ℝ) (w : L → ℝ) :
    test (stack (sectionAt Q w) I) (flat M) = probe Q M w := by
  simp only [probe,section_test,stack_test,flat]
  rfl

end LogRank.Moment

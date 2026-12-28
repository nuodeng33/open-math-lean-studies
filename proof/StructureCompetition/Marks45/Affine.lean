module

public import StructureCompetition.Marks45.Positions

/-!
# Affine value and slope changes on the thirteen entries

NIL-SECANT-44-CHECK.md §1. For a prescribed pair of distinct real
positions the change of all twenty-six entries has a linear inverse.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {p q : ℝ}

def evaluate (p q : ℝ) (d : Thirteen × Thirteen) :=
  (d.1+p • d.2,d.1+q • d.2)

def readAffine (p q : ℝ) (d : Thirteen × Thirteen) :=
  let r := (q-p)⁻¹ • (d.2-d.1)
  (d.1-p • r,r)

theorem read_evaluate (h : p ≠ q) (d : Thirteen × Thirteen) :
    readAffine p q (evaluate p q d) = d := by
  simp only [readAffine,evaluate,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀
    (sub_ne_zero.mpr h.symm),add_sub_cancel_right]

theorem evaluate_read (h : p ≠ q) (d : Thirteen × Thirteen) :
    evaluate p q (readAffine p q d) = d := by
  have he : ∀ r : Thirteen, d.1-p • r+q • r = d.1+(q-p) • r := by
    intro r
    rw [sub_smul]
    abel
  simp only [readAffine,evaluate,sub_add_cancel,he,smul_inv_smul₀
    (sub_ne_zero.mpr h.symm),add_sub_cancel]

def valueEquiv (p q : ℝ) (h : p ≠ q) :
    (Thirteen × Thirteen) ≃ₗ[ℝ] (Thirteen × Thirteen) where
  toFun := evaluate p q
  invFun := readAffine p q
  left_inv := read_evaluate h
  right_inv := evaluate_read h
  map_add' a b := by
    simp only [evaluate,Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk]
    congr 1 <;> abel
  map_smul' a b := by
    simp only [evaluate,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    exact Prod.ext (by simp [smul_comm p a]) (by simp [smul_comm q a])

theorem restore_entries {z : Chart} (h : p ≠ q) :
    readAffine p q (interpolate z p,interpolate z q) = (z.2.1,z.2.2.1) :=
  read_evaluate h (z.2.1,z.2.2.1)

end
end StructureCompetition.Marks45

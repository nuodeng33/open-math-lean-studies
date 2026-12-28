module

public import StructureCompetition.SignedGluing.ProductTest

/-!
# A fixed choice of six old coordinates

FIVE-JOINT.md §2. Use the normalized pivot rows one, X, X², X⁴,
X⁸ and X¹². Recovery in these coordinates is unchanged by variations of
the lower terms of the reduced columns.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev Six := Fin 6 → ℝ
abbrev Four := Fin 4 → ℝ

def oldVector (z : ℝ[X]) : Six :=
  ![z.coeff 0,z.coeff 1,z.coeff 2,z.coeff 4,z.coeff 8,z.coeff 12]

def oldValue (P : Prefix) (v : Six) :=
  C (v 3)*X^4+C (v 2)*X^2+C (v 1)*X+C (v 0)+
    C (v 4)*P.table.octic+C (v 5)*P.table.twelve

theorem old_value_eq (P : Prefix) (v : Six) :
    oldVector (oldValue P v) = v := by
  funext i
  fin_cases i <;> norm_num [oldVector,oldValue,BasisData.octic,BasisData.twelve,
    coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]

theorem old_value_mem (P : Prefix) (v : Six) : oldValue P v ∈ P.V := by
  have he := early.add_mem (early.add_mem (early.add_mem
    (mul_C_mem (v 3) early_X4) (mul_C_mem (v 2) early_X2)) (mul_C_mem (v 1) early_X))
      (constant_in early_one (v 0))
  rw [P.table_space]
  exact (basisSpace P.table.octic P.table.twelve).add_mem
    (old_mem ((augment early P.table.octic).add_mem (old_mem he)
      (mul_C_mem _ (new_mem _ _)))) (mul_C_mem _ (new_mem _ _))

theorem old_vector_eq {P : Prefix} {z : ℝ[X]} (h : z ∈ P.V) :
    oldValue P (oldVector z) = z := by
  rw [P.table_space] at h
  have he := P.table.reduced.retraction_fixed h
  rw [retraction_apply] at he
  simpa [oldValue,oldVector] using he

def quadVector (a : Quad) : Four := ![a.a,a.b,a.c,a.d]
def readQuad (x : Four) : Quad := ⟨x 0,x 1,x 2,x 3⟩
def rowsVector (r : Rows) : Six := ![r.p,r.i,r.j,r.x,r.y,r.z]
def readRows (x : Six) : Rows := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩

theorem quad_vector (a : Quad) : readQuad (quadVector a) = a := rfl
theorem rows_vector (r : Rows) : readRows (rowsVector r) = r := rfl

theorem read_quad (x : Four) : quadVector (readQuad x) = x := by
  funext i;fin_cases i <;> rfl

theorem read_rows (x : Six) : rowsVector (readRows x) = x := by
  funext i;fin_cases i <;> rfl

end
end StructureCompetition.SignedGluing

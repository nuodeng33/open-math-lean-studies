import KSFinalTransport
import KSFinalMeasured

namespace KSFinal
noncomputable section
open Forms
namespace Triple
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]


def flatten : Block (Square K N) ≃ₐ[K] Square K (Fin 3 × N) :=
  Matrix.compAlgEquiv (Fin 3) N K K

def enlarged (F : Family K I (Square K N)) : Family K I (Square K (Fin 3 × N)) :=
  (amplify F).transport flatten

theorem trace_flatten (x : Block (Square K N)) :
    tr K (Fin 3 × N) (flatten x) = trace (tr K N) x :=
  Matrix.trace_comp x

def formBlock (C : Square K N) : Block (Square K N) := Matrix.diagonal fun _ => C

theorem formBlock_inv (C : (Square K N)ˣ) :
    formBlock C.val * formBlock (C⁻¹).val = 1 := by
  rw [formBlock,formBlock,Matrix.diagonal_mul_diagonal]
  simp only [Units.mul_inv,Matrix.diagonal_one]

def form (C : (Square K N)ˣ) : (Square K (Fin 3 × N))ˣ where
  val := flatten (formBlock C.val)
  inv := flatten (formBlock (C⁻¹).val)
  val_inv := by rw [← map_mul,formBlock_inv,map_one]
  inv_val := by
    rw [← map_mul]
    have hv := formBlock_inv C⁻¹
    rw [inv_inv] at hv
    rw [hv,map_one]

variable (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
include hc

theorem form_skew : (form C).val.transpose = -(form C).val := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change formBlock C.val b a j i = -(formBlock C.val a b i j)
  by_cases he : a=b
  · subst b
    simp only [formBlock,Matrix.diagonal_apply_eq]
    exact flip hc _ _
  · simp [formBlock,he,Ne.symm he]

theorem adj_flatten (x : Block (Square K N)) :
    (adjoint (form C) (form_skew C hc)).ρ (flatten x) =
      flatten ((adj (adjoint C hc)).ρ x) := by
  let y : Block (Square K N) := Matrix.of fun a b => (x b a).transpose
  have ht : (flatten x).transpose = flatten y := rfl
  rw [adjoint_val,ht]
  change flatten (formBlock (C⁻¹).val) * flatten y * flatten (formBlock C.val) = _
  rw [← map_mul, ← map_mul]
  apply congrArg flatten
  ext a b : 1
  rw [formBlock, formBlock,Matrix.mul_diagonal,Matrix.diagonal_mul,adj_entry]
  rfl

theorem enlarged_axes (F : Family K I (Square K N))
    (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i) (i : I) :
    ((enlarged F).E i).transpose * (form C).val = (form C).val * (enlarged F).E i := by
  apply (adjoint_fixed (form C) (form_skew C hc) _).mp
  change (adjoint (form C) (form_skew C hc)).ρ (flatten ((amplify F).E i)) = flatten _
  rw [adj_flatten C hc,adj_fixed F (adjoint C hc) (fun j => (adjoint_fixed C hc _).mpr (hf j))]

variable [Invertible (2:K)]

theorem mask_flatten (x : Block (Square K N)) :
    (adjoint (form C) (form_skew C hc)).mask (flatten x) =
      flatten ((adj (adjoint C hc)).mask x) := by
  rw [Adjoint.mask_val,Adjoint.mask_val,map_smul,map_add,adj_flatten]

end Triple
end
end KSFinal

import Mathlib.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace KSRootGate

variable {k T : Type} [Field k] [AddCommGroup T] [Module k T]

/-- Four entries obtained by testing a kernel on a spherical object.
    A fourth entry for the identically zero upper-right slot is retained. -/
def onSphere (x y : k) : Matrix (Fin 2) (Fin 2) k := !![x,0;y,y]

def first : Matrix (Fin 2) (Fin 2) k := !![0,0;1,0]
def last : Matrix (Fin 2) (Fin 2) k := !![1,0;0,1]

theorem coefficients {x y a b : k}
    (h : onSphere x y = a • first + b • last) :
    x = y ∧ a = y ∧ b = y := by
  have h₀ := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 0 0) h
  have h₁ := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 1 0) h
  have h₂ := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 1 1) h
  simp [onSphere, first, last] at h₀ h₁ h₂
  exact ⟨h₀.trans h₂.symm,h₁.symm,h₂.symm⟩

theorem normalize {x y a b : k} (ne : x ≠ 0 ∨ y ≠ 0)
    (h : onSphere x y = a • first + b • last) (u v : T) :
    y ≠ 0 ∧ y⁻¹ • (a • u + b • v) = u + v ∧ y⁻¹ * (x+y) = 2 := by
  obtain ⟨he,ha,hb⟩ := coefficients h
  have nz : y ≠ 0 := ne.elim (fun n e => n (he.trans e)) id
  rw [he,ha,hb]
  exact ⟨nz,by rw [← smul_add,inv_smul_smul₀ nz],
    by rw [mul_add,inv_mul_cancel₀ nz,one_add_one_eq_two]⟩

end KSRootGate
import AxesChart

namespace KSAxes
open Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def plug (F : Matrix I I K) : List K → Matrix I I K
  | [] => 0
  | c :: l => c • (1 : Matrix I I K) + F * plug F l

theorem transport (F : Matrix I I K) (L : Matrix I J K) (A : Matrix J J K) (p : List K)
    (h : F * L = L * A) : plug F p * L = L * plug A p := by
  induction p with
  | nil => simp [plug]
  | cons c p ih =>
    simp only [plug]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc F, h, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]

def Restore (F : Matrix I I K) (a : ℕ) : Prop :=
  ∃ p : List K, plug (F ^ a) p = F

def Preserves (F : Matrix I I K) (L : Matrix I J K) : Prop :=
  ∃ A : Matrix J J K, F * L = L * A

theorem restoreChart (F : Matrix I I K) (L : Matrix I J K) (a : ℕ)
    (hr : Restore F a) (h : Preserves (F ^ a) L) : Preserves F L := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨A,ha⟩ := h
  exact ⟨plug A p, by simpa only [hp] using transport _ L A p ha⟩

end KSAxes

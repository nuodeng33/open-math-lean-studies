import DefectStepLine
import DefectStepLift

noncomputable section
namespace DefectStep

theorem raise_step {X Y : Graded} (D : Line X Y) (n : ℕ)
    (one : X.OneStep (n + 1)) (prev : Y.Top n) : X.Top (n + 1) := by
  intro y hy ty
  obtain ⟨x,hx,step⟩ := one y hy ty
  have ez := D.eA _ y hy
  have hx' := D.hA _ x hx
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega] at ez
  rw [show ((n + 1 : ℕ) : ℤ) - 2 + 1 = n by omega] at hx'
  have tz : Y.L (D.h x - D.e y) = 0 := by simp [D.Lh, D.Le, step, ty]
  obtain ⟨z,hz,eq⟩ := prev _ ((Y.A _).sub_mem hx' ez) tz
  have sel := D.qA _ z hz
  rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega] at sel
  refine ⟨((n : ℚ) + 1)⁻¹ • D.q z, (X.A _).smul_mem _ sel, ?_⟩
  have nz : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [map_smul, D.rule n x y z step eq, smul_smul, inv_mul_cancel₀ nz, one_smul]

structure Tower where
  stage : ℕ → Model
  line (b : ℕ) : Line (stage b).X (stage (b+1)).X

namespace Tower

def Range (d b j : ℕ) : Prop := 0 < j ∧ b + j ≤ d

def Conditions (T : Tower) (d : ℕ) : Prop :=
  ∀ b j, Range d b j → (T.stage b).Geometry j

def Test (T : Tower) (d : ℕ) : Prop :=
  ∀ b j, Range d b j → (T.stage b).Vanish j

theorem at_top {T : Tower} {d : ℕ} (G : T.Conditions d) (V : T.Test d)
    (b j : ℕ) (h : b + j ≤ d) : (T.stage b).X.Top j := by
  induction j generalizing b with
  | zero =>
    intro y hy _
    refine ⟨y, by simpa using hy, by simp⟩
  | succ n ih =>
    have r : Range d b (n+1) := ⟨Nat.succ_pos n, h⟩
    exact raise_step (T.line b) n
        (Model.from_special (G b (n+1) r) (V b (n+1) r)) (ih (b+1) (by omega))

end Tower
end DefectStep

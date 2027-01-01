module

public import LogRank.CrossProbe

/-! A common test built from two lists of rectangular matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y] {m : ℕ}

def Flat (K : ℝ) (S : Y → Matrix H (Fin m) ℝ) : Prop :=
  ∀ x, avg univ (fun i => test (S i)ᵀ x) ≤ K^4 / (Fintype.card H : ℝ) * (x ⬝ᵥ x)

def Thin (S : Y → Matrix H (Fin m) ℝ) : Prop :=
  ∀ i c, test (S i) c ≤ 4 / (m : ℝ) * (c ⬝ᵥ c)

def Score (Q : Matrix Z (H × L) ℝ) (S : Y → Matrix H (Fin m) ℝ)
    (T : Y → Matrix L (Fin m) ℝ) : ℝ :=
  avg univ fun i => avg univ fun j => test Q (flat (S i * (T j)ᵀ))

def armScale (H Y : Type) [Fintype H] [Fintype Y] (m : ℕ) : ℝ :=
  √((Fintype.card H : ℝ) / ((m : ℝ) * Fintype.card Y))

def bellScale (H L Y : Type) [Fintype H] [Fintype L] [Fintype Y] (m : ℕ) (K : ℝ) : ℝ :=
  √((Fintype.card H : ℝ) * Fintype.card L / ((m : ℝ) * (Fintype.card Y : ℝ)^2 * K^8))

def arm (S : Y → Matrix H (Fin m) ℝ) (c : Fin m → ℝ) : Matrix H Y ℝ :=
  Matrix.of fun a i => armScale H Y m * (S i *ᵥ c) a

def bell (K : ℝ) (S : Y → Matrix H (Fin m) ℝ)
    (T : Y → Matrix L (Fin m) ℝ) : Matrix (H × L) (Y × Y) ℝ :=
  Matrix.of fun p q => bellScale H L Y m K * (S q.1 * (T q.2)ᵀ) p.1 p.2

end LogRank.Graft

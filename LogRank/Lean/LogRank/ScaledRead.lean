module

public import LogRank.ScaledCuts

/-! Damping the input of any iterated read is equivalent to damping every probe column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


theorem scale_chain (c : ℝ) {s : ℕ} (u : Fin s → Key Z d → ℝ) :
    damp Z d c *ᵥ mixChain u = mixChain (fun i => damp Z d c *ᵥ u i) := by
  induction s with
  | zero => rw [mixChain,mixChain,damp_one]
  | succ s ih => rw [chain_step,scale_mix,ih,chain_step]

theorem scale_read (c : ℝ) (H : Matrix (Key Z d) L ℝ) (f : Key Z d → ℝ) (s : ℕ) :
    read (damp Z d c * H) f s = read H (damp Z d c *ᵥ f) s := by
  funext y
  rw [Square.read,Square.read,dotProduct_comm (damp Z d c *ᵥ f),adjoint,damp_symm,scale_chain,dotProduct_comm]
  rfl

theorem scale_measure [Fintype L] (c : ℝ) (H : Matrix (Key Z d) L ℝ)
    (P : Matrix (Key Z d) I ℝ) (s : ℕ) :
    measure (damp Z d c * H) P s = measure H (damp Z d c * P) s := by
  unfold Square.measure
  exact sum_congr rfl fun i _ => congrArg en (scale_read c H (P.col i) s)

end LogRank.Rounds

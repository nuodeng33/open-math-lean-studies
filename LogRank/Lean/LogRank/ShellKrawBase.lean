module

public import LogRank.HaloWalsh

/-! The sum of the individual coordinate characters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Fork

def R {n : ℕ} (t : Fin n → ZMod 2) : ℝ :=
  ∑ j : Fin n, walshChar (Pi.single j 1) t

end LogRank.Shell

module

public import LogRank.FastInvEnergy

/-! The scale and the coefficient allowance for the doubled readout. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

def rate (d : ℕ) : ℝ := 65536 * ((d : ℝ) + 1)^3

def allowance (d : ℕ) : ℝ := (2 : ℝ)^(100*d) * (d.factorial : ℝ)^3

end LogRank.Square.Fast.DoubleMark

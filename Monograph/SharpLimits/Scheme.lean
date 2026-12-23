module

public import SharpLimits.Tail

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {m h R j q t z r : ℕ}

theorem Resources.valid (e : Efficient m r h t) (le : r ≤ totalCost m)
    (x : Resources m r h R j q t z) (hj : 0 < j) (initial : (toll R^3)^(2^j) ≤ 2) :
    Nonempty (Scheme (4*width R j q z) (allowance m h t) (j+q) (pairCount h) r (3^q*z)
      (initialBound m h) (factor h t) (atomBound m h t)) := by
  let a := 3^q*z
  have ha : 0 < a := x.ctrl.pos
  have bound : a ≤ 3^q*(512*z) :=
    Nat.mul_le_mul_left _ (by omega : z ≤ 512*z)
  obtain ⟨i,c,old,spent,one,loss⟩ := x.ctrl.ordinary_block hj initial bound
    (show R^j*(4^q*(512*z)) ≤ width R j q z from le_rfl)
    (show 2^(j+q)*scope h ≤ tests h j q from le_rfl)
  have eq : 3^q*(512*z) = 512*a := by unfold a;ring
  rw [eq] at old spent
  have j₁ := x.ctrl.final (show a ≤ 32*a by omega) (show 16*(32*a) ≤ 512*a by omega)
  have j₂ := x.ctrl.final (show a ≤ 2*a by omega) (show 16*(2*a) ≤ 32*a by omega)
  have ww : 1 ≤ (factor h t:ℝ) := by exact_mod_cast factor_pos h t
  have pm : 0 < m := by have := e.total; omega
  exact ⟨⟨i,512*a,32*a,2*a,scope h,c,8,8,2^t,lowBound h t,old,j₁,j₂,
    by omega,by omega,by omega,le_rfl,by omega,le_rfl,one,cost_end x.time one loss,
    ww,by unfold atomBound;positivity,mass_scale pm le,mass_low e.param,mass_diff e,
    mass_ok e x.cap⟩⟩

theorem Resources.block (e : Efficient m r h t) (le : r ≤ totalCost m)
    (x : Resources m r h R j q t z) (hj : 0 < j) (initial : (toll R^3)^(2^j) ≤ 2) :
    ¬NoIdentity m r := by
  obtain ⟨s⟩ := x.valid e le hj initial
  exact blocked e x.slots x.deep x.fits x.growth s

end
end MultiplicationBudget.SharpLimits

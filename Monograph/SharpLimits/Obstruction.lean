module

public import SharpLimits.Scheme

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

open Filter Topology SecondTerm

variable {c : ℝ}

theorem sharp_obstruction (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r → ¬NoIdentity m r := by
  obtain ⟨h,large,fit⟩ := regime hc
  obtain ⟨j,pos,init⟩ := initial_depth h
  obtain ⟨R,wide,nr⟩ := narrow j
  have hp : 0 < h := by omega
  have hr : 0 < R := by omega
  filter_upwards [fit,(cycles_grow hp).eventually (eventually_large hp hr j),
    eventually_gt_atTop 0,T_atTop.eventually_gt_atTop 0] with m fm big pm top
  intro r near ok
  have e := fm r near
  obtain ⟨_,n,c,_,_,_,le,_,bound,_⟩ := Scale.necessary e ok
  have cost : r ≤ totalCost m := le_trans (by omega : r ≤ totalCost n) (cost_mono le)
  have res := resources wide init e cost (cap hp pm top).2 big
  exact res.block e cost pos nr ok

/-- No bound is imposed on the degrees of intermediate products. -/
theorem identity (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2-c*(m:ℝ)^2/T m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  filter_upwards [sharp_obstruction hc] with m h
  intro r near
  by_contra! rel
  apply h r near
  intro q van
  by_contra ne
  obtain ⟨v,hv,bad⟩ := rel q ne
  exact bad (van _ hv)

theorem sharp_deficit (hc : c < 1) :
    ∀ᶠ m : ℕ in atTop, c*(m:ℝ)^2/T m < (m:ℝ)^2-D m ∧
      c*(m:ℝ)^2/T m < SecondTerm.deficit m := by
  filter_upwards [sharp_obstruction hc] with m h
  have no : NoIdentity m (D m) := (D_greatest m).1
  have top := lt_of_not_ge (fun near => h _ near no)
  have le : (d m:ℝ) ≤ D m := by exact_mod_cast d_le_D m
  unfold SecondTerm.deficit
  constructor <;> linarith only [top,le]

end
end MultiplicationBudget.SharpLimits

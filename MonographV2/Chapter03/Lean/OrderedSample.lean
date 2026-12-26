module
public import OrderedB.Witness
public import ReflectionB.GenericParity

/-! Original ordered samples from Section 3.1. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Polynomial Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 48000

theorem two_sample_slots :
    alpha z0=1 ∧ pivot z0 0 (-2) = -5 ∧
    (V z0 0 (-2)).coeff 6=5 ∧ (L z0 0 (-2)).coeff 6= -9 ∧
    (L z0 0 (-2)).coeff 5=5 ∧ (P z0 0 (-2)).coeff 11= -5 ∧
    (P z0 0 (-2)).coeff 10=7 ∧ (P z0 0 (-2)).coeff 9= -27 ∧
    e2 z0 0 (-2)= -2 ∧ e1 z0 0 (-2)=3 ∧ old z0 2 (-5) := by
  obtain ⟨hD,hY⟩ := Example.actual
  obtain ⟨hv,hp,_,_,hl⟩ := Example.division
  obtain ⟨hh,ha,h11,h2,h1⟩ := old_discrepancy
  have raw : (V z0 0 (-2)).coeff 6=5 ∧ (L z0 0 (-2)).coeff 6= -9 ∧
      (L z0 0 (-2)).coeff 5=5 ∧ (P z0 0 (-2)).coeff 10=7 ∧
      (P z0 0 (-2)).coeff 9= -27 := by
    unfold L V P
    simp only [hD,hY,hv,hp,hl]
    norm_num [Example.V,Example.P,Example.L,coeff_X_pow,coeff_X]
  obtain ⟨h6,hl6,hl5,h10,h9⟩ := raw
  exact ⟨ha,hh,h6,hl6,hl5,h11,h10,h9,h2,h1,on_slice⟩

theorem sample_regular_open (b : Bool) :
    (vand (ZMod 101)).det = 87 ∧
    (sampleJac b (ZMod 101)).det = (if b then 7 else 28) ∧
    determinant b ≠ 0 ∧ Reduces (determinant b) (if b then 50 else 99) ∧
    ∀ U ∈ 𝓝 (target b), ∃ W : Set Center, W.Nonempty ∧ IsOpen W ∧
      W ⊆ U ∩ allCentered ∩ missesBoth :=
  ⟨grid_mod,sample_mod b,(certificate b).1,(certificate b).2.1,missed_open_image b⟩

theorem generic_ordered_degree :
    AlgebraicIndependent ℚ family ∧ FiniteDimensional Kfield Lfield ∧
    0 < N ∧ (Odd N → dSix=32) :=
  ⟨family_independent,degree_finite,degree_positive,dSix_of_odd⟩

#print axioms two_sample_slots
#print axioms sample_regular_open
#print axioms generic_ordered_degree
end
end MultiplicationBudget.OrderedB

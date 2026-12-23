module

public import RawDispersion.Main

@[expose] public section
namespace MultiplicationBudget.RawDispersion
open CutRanks Variations Packing Packing.Scale DiffuseObstruction Polynomial SecondTerm Filter Finset
noncomputable section

open BudgetAsymptotics.Circuit

/-- SHIFT-DISPERSION (1) for any prescribed positive tolerance on γ.
The set S is the actual support, with no repeated labels or zero weights. -/
theorem arbitrary {c ε : ℝ} (hc : c < 1) (pos : 0 < ε) :
    ∃ γ C₀ C η : ℝ, 0 < γ ∧ γ < ε ∧ γ < 1 ∧ 0 < C₀ ∧ 0 < C ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (F : Type) (_ : Field F) (_ : CharZero F)
        (V : ℕ → Space F) (y : F[X]), Prefixes V n → y ∈ V n →
        AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) →
        (((n^2+4*n+1-r:ℕ):ℝ)+n)*Real.logb 2 n ≤ c*n^2 →
        ∃ (S : Finset ℕ) (μ : S → ℝ), Probability μ ∧
          (∀ d ∈ S, 0 < d ∧ ∃ f ∈ V ⌊(1-γ)*n⌋₊, f ≠ 0 ∧ f.natDegree = d) ∧
          (∀ i : S, 0 < μ i ∧ μ i ≤ C₀/n) ∧
          ∀ L : ℕ, C*Real.logb 2 n ≤ L → ∀ a : ℕ,
            convolution (fun i : S => i.val) μ L a ≤ (n:ℝ)^(-(2+η)) := by
  obtain ⟨δ,C₀,C,η,pδ,hδ,h₀,hC,hη,all⟩ := uniform hc
  obtain ⟨γ,hγ,small⟩ := exists_between (lt_min pos pδ)
  obtain ⟨he,le⟩ := lt_min_iff.mp small
  refine ⟨γ,C₀,C,η,hγ,he,le.trans hδ,h₀,hC,hη,?_⟩
  filter_upwards [all] with n h
  intro r F _ _ V y valid hit ind paid
  obtain ⟨S,μ,prob,mass,tail,src⟩ := h r F _ _ V y valid hit ind paid
  refine ⟨S,μ,prob,?_,mass,tail⟩
  intro d hd
  obtain ⟨high,mem⟩ := src γ hγ.le le.le d hd
  exact ⟨by omega,mem⟩

end
end MultiplicationBudget.RawDispersion

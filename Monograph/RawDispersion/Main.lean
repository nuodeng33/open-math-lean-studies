module

public import RawDispersion.Prefix

@[expose] public section
namespace MultiplicationBudget.RawDispersion
open CutRanks Variations Packing Packing.Scale DiffuseObstruction Polynomial SecondTerm Filter Finset
noncomputable section

open BudgetAsymptotics.Circuit

/-- One law works for all sufficiently late cuts, with the gate
threshold and all three bounds depending on the cost constant only. -/
theorem uniform {c : ℝ} (hc : c < 1) :
    ∃ δ C₀ C η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C₀ ∧ 0 < C ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (F : Type) (_ : Field F) (_ : CharZero F)
        (V : ℕ → Space F) (y : F[X]), Prefixes V n → y ∈ V n →
        AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) →
        (((n^2+4*n+1-r:ℕ):ℝ)+n)*Real.logb 2 n ≤ c*n^2 →
        ∃ (S : Finset ℕ) (μ : S → ℝ), Probability μ ∧
          (∀ i : S, 0 < μ i ∧ μ i ≤ C₀/n) ∧
          (∀ L : ℕ, C*Real.logb 2 n ≤ L → ∀ a : ℕ,
            convolution (fun i : S => i.val) μ L a ≤ (n:ℝ)^(-(2+η))) ∧
          ∀ γ : ℝ, 0 ≤ γ → γ ≤ δ → ∀ d ∈ S, 4 ≤ d ∧
            ∃ f ∈ V ⌊(1-γ)*n⌋₊, f ≠ 0 ∧ f.natDegree = d := by
  obtain ⟨h,large,good⟩ := regime hc
  have ph : 0 < h := by omega
  have bh : 0 < budget h := by have := rate_pos ph; unfold budget; positivity
  refine ⟨1/h,32*h,budget h,exponent h,by positivity,
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < h by omega)),
    by positivity,by positivity,exponent_pos ph,?_⟩
  filter_upwards [good,T_atTop.eventually_gt_atTop 0,short_clock ph] with n hg time depth
  intro r F _ _ V y valid hit ind paid
  obtain ⟨P,b,v,rfl⟩ := valid.route
  have e := hg r (near time paid)
  obtain ⟨ne,x,law⟩ := e.source v le_rfl hit ind
  obtain ⟨S,μ,prob,atoms,src,conv⟩ := support x
  obtain ⟨mass,tail⟩ := law.powers e depth
  refine ⟨S,μ,prob,fun i => ⟨(atoms i).1,(atoms i).2.le.trans (mass i.val)⟩,?_,?_⟩
  · exact fun L le a => (conv L a).le.trans (tail L le a)
  intro γ zero small d hd
  obtain ⟨j,rfl⟩ := src _ hd
  obtain ⟨atCut,inRange⟩ := prefix_bounds e zero small
  obtain ⟨mem,high⟩ := mem_filter.mp (law.supported j)
  exact ⟨high,(v.pivots inRange _).mp (v.subset atCut inRange mem)⟩

end
end MultiplicationBudget.RawDispersion

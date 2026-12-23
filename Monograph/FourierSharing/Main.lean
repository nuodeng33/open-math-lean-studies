module

public import FourierSharing.Scale

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}
variable {l : ι → ℕ} {h : ι → ℝ} {q : ℕ}
variable {K t T : ℝ} {L : ι → ℝ}

/-- Uniform draws from the entire union are used for the minimum.
The remaining Fourier product represents an independent integer sum.
The price of discarding small characteristic values is paid by two
reserved powers from the first source. -/
theorem reduce (data : Groups U P j) (scale : Scale U P L K t)
    (ratio : (allP U P).card ≤ 12*(P j).card)
    (large : ∀ i ∈ U, 2^71*L i*Real.logb 2 (L i) ≤ h i) (limit : T ≤ 2*t) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (y : A → ℤ),
      (∀ t', fourier y t' = (residual U P j (repeatCount K L P) t':ℂ)) ∧
      (∀ t', ‖fourier y t'‖ = residual U P j (repeatCount K L P) t') ∧
      ∀ b : ℝ, (∀ a : ℤ, atom (fun u : (Fin (count t) → ↥(allP U P)) × A =>
        samples (value (allP U P)) (count t) u.1 + y u.2) a ≤ b) →
      (∫ t' in Set.Icc (0:ℝ) 1, product U P j h t') ≤
        b + 12*(t/(allP U P).card)*(2:ℝ)^(-T) := by
  classical
  obtain ⟨A,_,_,y,rep,norm,bound⟩ := data.eliminate (scale.fit large j)
  exact ⟨A,inferInstance,inferInstance,y,rep,norm,fun b cap =>
    (bound b cap).trans (add_le_add_right (error scale.time limit ratio data.nonempty) _)⟩

theorem geometric_ratio (data : Groups U P j) (scale : Scale U P L K t)
    (base : L j*K/2 ≤ (P j).card) (decay : (∑ i ∈ U, L i) ≤ 3*L j) :
    (allP U P).card ≤ 12*(P j).card := by
  have upper := sum_le_sum scale.width
  simp only [←Finset.sum_mul,←Finset.mul_sum,←Nat.cast_sum,←card_biUnion data.apart] at upper
  have paid := mul_le_mul_of_nonneg_right decay scale.positive.le
  exact_mod_cast (show ((U.biUnion P).card:ℝ) ≤ 12*(P j).card by
    linarith only [upper,paid,base])

end
end MultiplicationBudget.FourierSharing

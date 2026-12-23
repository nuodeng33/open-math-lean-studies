module

public import FourierSharing.Terms

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}
variable {l : ι → ℕ} {h : ι → ℝ} {q : ℕ}
variable [DecidableEq ι]

lemma fits_nonneg (fit : ∀ i ∈ U, 16*q*portions U P i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) :
    ∀ i ∈ U, 0 ≤ h i := fun i hi => le_trans (by
      unfold portions
      split <;> positivity) (fit i hi)

theorem Groups.integral (data : Groups U P j)
    (fit : ∀ i ∈ U, 16*q*portions U P i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) :
    (∫ t in Set.Icc (0:ℝ) 1, product U P j h t) ≤
      (∫ t in Set.Icc (0:ℝ) 1, ‖uniform (allP U P) t‖^(2*q)*residual U P j l t) +
      (1/2:ℝ)^q/(P j).card := by
  let W := Set.Icc (0:ℝ) 1
  have left : IntegrableOn (fun t => ‖uniform (allP U P) t‖^(2*q)*residual U P j l t) W :=
    (((distribution data.nonempty).continuous.norm.pow _).mul
      (data.continuous_residual l)).integrableOn_Icc
  have right : IntegrableOn (fun t => (1/2:ℝ)^q*‖uniform (P j) t‖^2) W :=
    (continuous_const.mul ((distribution (data.live j data.first)).continuous.norm.pow
      2)).integrableOn_Icc
  have original : IntegrableOn (product U P j h) W :=
    (continuous_product (fits_nonneg fit)).integrableOn_Icc
  have sum := (show Integrable (fun t => ‖uniform (allP U P) t‖^(2*q)*residual U P j l t +
      (1/2:ℝ)^q*‖uniform (P j) t‖^2) (volume.restrict W) from left.add right)
  refine (integral_mono original sum (data.copy fit)).trans_eq ?_
  rw [integral_add left right,integral_const_mul,uniform_square (data.live _ data.first)]
  ring

theorem Groups.eliminate (data : Groups U P j)
    (fit : ∀ i ∈ U, 16*q*portions U P i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (y : A → ℤ),
      (∀ t, fourier y t = (residual U P j l t:ℂ)) ∧
      (∀ t, ‖fourier y t‖ = residual U P j l t) ∧
      ∀ b : ℝ, (∀ a : ℤ, atom (fun u : (Fin q → ↥(allP U P)) × A =>
        samples (value (allP U P)) q u.1 + y u.2) a ≤ b) →
      (∫ t in Set.Icc (0:ℝ) 1, product U P j h t) ≤ b + (1/2:ℝ)^q/(P j).card := by
  obtain ⟨A,_,_,y,rep⟩ := data.residual_form l
  have forms (t : ℝ) := (congrFun rep t).symm
  refine ⟨A,inferInstance,inferInstance,y,forms,fun t => ?_,?_⟩
  · simp only [forms,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (residual_nonneg ..)]
  intro b cap
  have := data.nonempty.to_subtype
  have bound := sum_bound (samples (value (allP U P)) q) y forms cap
  simp_rw [fourier_samples,norm_pow,←pow_mul,mul_comm q 2] at bound
  exact (data.integral fit).trans (add_le_add_left bound _)

end
end MultiplicationBudget.FourierSharing

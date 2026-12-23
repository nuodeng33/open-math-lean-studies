module

public import FourierSharing.Uniform

@[expose] public section
namespace MultiplicationBudget.FourierSharing
open FrequencyPacking DiscreteFourier Finset MeasureTheory
noncomputable section

open scoped BigOperators ComplexConjugate
variable {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {S : Finset ℕ} {j : ι}
variable {l : ι → ℕ} {h : ι → ℝ} {q : ℕ}

def joined (P : ι → Finset ℕ) (j i : ι) (t : ℝ) :=
  mixed (uniform (P i) t) (uniform (P j) t)

def residual (U : Finset ι) (P : ι → Finset ℕ) (j : ι) (l : ι → ℕ) (t : ℝ) :=
  bundle U l (fun i => uniform (P i)) (uniform (P j)) t

def product (U : Finset ι) (P : ι → Finset ℕ) (j : ι) (h : ι → ℝ) (t : ℝ) :=
  ∏ i ∈ U, ‖joined P j i t‖^(h i)

lemma Groups.residual_form (data : Groups U P j) (l : ι → ℕ) :
    Spectral (fun t => (residual U P j l t:ℂ)) :=
  bundle_representation (v := fun i => uniform (P i))
    (fun i hi => distribution (data.live i hi)) (distribution (data.live _ data.first)) l

lemma Groups.continuous_residual (data : Groups U P j) (l : ι → ℕ) :
    Continuous (residual U P j l) := by
  have h := (data.residual_form l).continuous
  exact h.re

lemma residual_nonneg (U : Finset ι) (P : ι → Finset ℕ) (j : ι) (l : ι → ℕ) (t : ℝ) :
    0 ≤ residual U P j l t := envelope_pos ..

lemma continuous_joined (P : ι → Finset ℕ) (j i : ι) : Continuous (joined P j i) :=
  ((fourier_continuous _).add (fourier_continuous _)).div_const _

lemma continuous_product (hh : ∀ i ∈ U, 0 ≤ h i) :
    Continuous (product U P j h) := by
  unfold product
  exact continuous_finsetProd _ fun i hi =>
    (continuous_joined _ _ _).norm.rpow_const (fun _ => Or.inr (hh i hi))

variable [DecidableEq ι]

lemma Groups.copy (data : Groups U P j)
    (fit : ∀ i ∈ U, 16*q*portions U P i+(2*l i:ℕ)+(if i=j then 2 else 0) ≤ h i) (t : ℝ) :
    product U P j h t ≤ ‖uniform (allP U P) t‖^(2*q)*residual U P j l t +
      (1/2:ℝ)^q*‖uniform (P j) t‖^2 := by
  have incl : ∀ i ∈ U, 0 ≤ portions U P i := fun _ _ => by unfold portions;positivity
  have wt : ∀ i ∈ U, ‖uniform (P i) t‖ ≤ 1 :=
    fun i hi => (distribution (data.live _ hi)).bound _
  have le := pointwise (v := fun i => uniform (P i) t) incl data.normal wt
    (wt _ data.first) data.first fit
  have eq : mixed (uniform (P j) t) (uniform (P j) t) = uniform (P j) t :=
    by unfold mixed;ring
  rw [data.pool t,eq] at le
  exact le

end
end MultiplicationBudget.FourierSharing

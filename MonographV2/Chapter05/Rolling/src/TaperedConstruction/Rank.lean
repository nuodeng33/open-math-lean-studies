module

public import TaperedConstruction.Prefix
public import TaperedConstruction.Variation

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit
variable {r n : ℕ}

theorem column_direction (p : Formal (Fin (r+1))) (i j : Fin (r+1)) :
    linearization (coefficients r p) (Pi.single (some i) 1) j = (variation i p).coeff j.val := by
  change slope (p.coeff j.val) (Pi.single (some i) 1) = _
  rw [slope_apply,Finset.sum_eq_single (some i),variation_coeff,MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_pderiv,Pi.single_eq_same]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,mul_zero]
  · simp

theorem full_of_starts {p : Formal (Fin (r+1))}
    (h : ∀ i, Starts (variation i p) i.val) : Full none (coefficients r p) := by
  intro y
  let D := linearization (coefficients r p)
  have triangular (k : ℕ) (hk : k ≤ r+1) :
      ∃ v : Point (Option (Fin (r+1))), v none = 0 ∧ ∀ j : Fin (r+1), j.val < k → D v j = y j := by
    induction k with
    | zero => exact ⟨0,rfl,fun _ h => by omega⟩
    | succ k ih =>
      let i : Fin (r+1) := ⟨k,hk⟩
      obtain ⟨v,hv,he⟩ := ih (by omega)
      let c := (y i - D v i) / (variation i p).coeff i.val
      refine ⟨v + c • Pi.single (some i) 1,by simp [hv],fun j hj => ?_⟩
      have hc : D (Pi.single (some i) 1) j = (variation i p).coeff j.val := column_direction p i j
      rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc]
      rcases lt_or_eq_of_le (show j.val ≤ i.val from Nat.le_of_lt_succ hj) with lt|eq
      · rw [he j lt,(h i).1 j lt,mul_zero,add_zero]
      rw [Fin.ext eq]
      rw [show c * (variation i p).coeff i.val = y i - D v i from div_mul_cancel₀ _ (h i).2]
      ring
  obtain ⟨v,hv,he⟩ := triangular _ le_rfl
  exact ⟨v,hv,funext (fun j => he j j.isLt)⟩

theorem regular_of_starts {p : Formal (Fin (r+1))}
    (run : Schedule r ε (start (Weights (Fin (r+1)))) n p)
    (hd : p.natDegree ≤ r) (hz : origin p = 0)
    (h : ∀ i, Starts (variation i p) i.val) :
    Regular r n none p := by
  refine ⟨run,hd,?_,full_of_starts h⟩
  funext j
  rw [coords,MvPolynomial.eval_zero,coefficients,← origin_coeff,hz]
  simp

end
end MultiplicationBudget.TaperedConstruction

import FirstPoleTiedTerminalClosed
import FirstPoleTiedTerminalJoin
import FirstPoleTiedEndXi

/-! The transformed leading equations eliminate both t charts. The choice of the reciprocal point allows the other affine coordinate to have a pole. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 12000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

def clearU (w : Fin 11 → K) : Fin 11 → K := fun i => if i=7 then 0 else w i

theorem no_end_point (V : Valuation K Γ)
    [CharP (ResidueField V.valuationSubring) 31] (w : Fin 11 → K)
    (t : w 6=1) (sm : ∀ i,i≠6 → i≠7 → i≠8 → V (w i)<1)
    (c : 1<V (w 8)) (live : w 0≠0)
    (eq : ∀ j,evalTerms (topTable j) w=0) : False := by
  let y := clearU (endPoint w)
  have n : w 8≠0 := (map_ne_zero V).mp (zero_lt_one.trans c).ne'
  have x := product_small V w t sm (eq 4)
  have v : V ((w 8)⁻¹)<1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c
  have rows (i : Fin 9) : evalTerms (endRows i) y=0 := by
    rw [erase_unused dropU _ (endFree i) (endPoint w) y (by
      intro j hj
      have h : j≠7 := of_decide_eq_false hj
      exact ite_eq_right h)]
    exact end_equations w t n eq i
  refine inspect V endW endRows endL endIdx endFixed endPositive endCover endLeast
    y ?_ ⟨0,live⟩ ?_ rows (fun k w h => no_terminal k w h)
  · intro i
    fin_cases i
    · exact sm 0 (by decide) (by decide) (by decide)
    · exact sm 1 (by decide) (by decide) (by decide)
    · exact sm 2 (by decide) (by decide) (by decide)
    · exact sm 3 (by decide) (by decide) (by decide)
    · exact sm 4 (by decide) (by decide) (by decide)
    · exact x
    · exact v
    · exact sm 9 (by decide) (by decide) (by decide)
    · exact sm 10 (by decide) (by decide) (by decide)
  intro i hi
  have split : ∀ j,endW j=0 → j=6 ∨ j=7 := by decide +kernel
  rcases split i hi with rfl | rfl
  · change V 1≤1 ∧ ground V 1=((1:ℕ):ResidueField V.valuationSubring)
    simp [ground_one]
  · change V 0≤1 ∧ ground V 0=((0:ℕ):ResidueField V.valuationSubring)
    simp [ground_zero]

#print axioms no_end_point
end
end MultiplicationBudget.BReflection.Balanced.Blowup

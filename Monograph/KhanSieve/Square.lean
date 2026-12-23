module

public import KhanSieve.Tilted
public import KhanSieve.Mixed

/-! Cancellation of two squares of a common degree saves four coefficients. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

variable {c d : K}

theorem square_cost (hf : Row V a f 1) (hg : Row V a g 1)
    (hF : Row V a F 1) (hG : Row V a G 1)
    (df : Defined (generated s) V) (piv : Pivots V D) (h : c+d = 0)
    (ha : 0 < (lower D a).card) :
    Cost s (c • (f*g)+d • (F*G)) (4*(lower D a).card-2) := by
  have hA : Row V a (c • (f-F)+c • (g-G)) 0 := by
    simpa only [add_zero] using ((hf.diff hF).scale_low c).add ((hg.diff hG).scale_low c)
  rw [show c • (f*g)+d • (F*G) =
      (c • (f-F)+c • (g-G))*g+(c • (g-G))*(F-g) by
    rw [show d = -c from eq_neg_of_add_eq_zero_right h]
    simp only [smul_eq_C_mul,map_neg]
    ring]
  exact tilted_cost hA ((hg.diff hG).scale_low c) (hF.diff hg) hg df piv ha

omit [CharZero K] in
lemma top_sum (hf : Clean V f) (hg : Clean V g) (hF : Clean V F) (hG : Clean V G)
    (eq : f.natDegree + g.natDegree = z) (eq' : F.natDegree + G.natDegree = z)
    (hw : w.natDegree < z)
    (he : p = w+(c • (f*g)+d • (F*G))) : p.coeff z = c+d := by
  have t : (f*g).coeff z = 1 := by
    rw [← eq,← natDegree_mul hf.normal.ne_zero hg.normal.ne_zero]
    exact (hf.normal.mul hg.normal).coeff_natDegree
  have u : (F*G).coeff z = 1 := by
    rw [← eq',← natDegree_mul hF.normal.ne_zero hG.normal.ne_zero]
    exact (hF.normal.mul hG.normal).coeff_natDegree
  rw [he]
  simp [smul_eq_C_mul,t,u,coeff_eq_zero_of_natDegree_lt hw]

end
end MultiplicationBudget.KhanSieve

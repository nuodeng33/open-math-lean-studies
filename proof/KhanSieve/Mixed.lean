module

public import KhanSieve.Scaling

/-! Two top products with the same ordered bidegree and nonzero sum of leading terms. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

variable {c d : K}

omit [CharZero K] in
lemma Row.diff (h : Row V a f c) (h' : Row V a g c) : Row V a (f-g) 0 := by
  simpa only [sub_self] using h.sub h'

omit [CharZero K] in
lemma mixed_formula (f g F G : K[X]) (h : c+d ≠ 0) :
    c • (f*g) + d • (F*G) =
    ((c+d)⁻¹ • (c • f + d • F))*(c • g + d • G) +
      ((c*d*(c+d)⁻¹) • (f-F))*(g-G) := by
  have id : C ((c+d)⁻¹) * (C c + C d) = 1 := by
    rw [← map_add,← map_mul,inv_mul_cancel₀ h,map_one]
  simp only [smul_eq_C_mul,map_mul]
  linear_combination -(C c*f*g+C d*F*G)*id

theorem mixed_cost (hf : Row V a f 1) (hg : Row V b g 1)
    (hF : Row V a F 1) (hG : Row V b G 1)
    (df : Defined (generated s) V) (piv : Pivots V D) (h : c+d ≠ 0)
    (ha : 0 < (lower D a).card) :
    Cost s (c • (f*g)+d • (F*G)) (2*(lower D a).card + 2*(lower D b).card) := by
  have ra : Row V a ((c+d)⁻¹ • (c • f + d • F)) 1 := by
    simpa only [mul_one,inv_mul_cancel₀ h] using
      ((hf.smul c).add (hF.smul d)).smul (c+d)⁻¹
  have rb := (hg.smul c).add (hG.smul d)
  have rc := (hf.diff hF).scale_low (c*d*(c+d)⁻¹)
  have rd := hg.diff hG
  rw [mixed_formula _ _ _ _ h]
  exact (((ra.cost df piv (generated s).one_mem).mul (rb.free df piv)).add
    (low_product rc rd df piv)).mono (by omega)

end
end MultiplicationBudget.KhanSieve

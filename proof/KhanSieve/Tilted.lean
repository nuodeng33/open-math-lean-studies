module

public import KhanSieve.Scaling

/-! Alternating two-product expression with one monic row and three lower rows. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

variable {A B H : K[X]}

omit [CharZero K] in
lemma tilted (A B H g : K[X]) (c d : K) (ne : d ≠ 0) :
    A*g+B*H = A*(g-c • (d⁻¹ • B))+(d⁻¹ • B)*(d • H+c • A) := by
  have id : C d⁻¹ * C d = (1 : K[X]) := by rw [← map_mul,inv_mul_cancel₀ ne,map_one]
  simp only [smul_eq_C_mul]
  linear_combination -(B*H)*id

theorem tilted_cost (hA : Row V a A 0) (hB : Row V a B 0)
    (hH : Row V a H 0) (hg : Row V a g 1)
    (df : Defined (generated s) V) (piv : Pivots V D)
    (ha : 0 < (lower D a).card) :
    Cost s (A*g+B*H) (4*(lower D a).card-2) := by
  have ca := hA.cost df piv (generated s).zero_mem
  by_cases hn : B = 0
  · rw [hn,zero_mul,add_zero]
    exact (ca.mul (hg.cost df piv (generated s).one_mem)).mono (by omega)
  obtain ⟨j,hj,ne⟩ := hB.inner piv hn
  have cg : Row V a (g-g.coeff j • ((B.coeff j)⁻¹ • B)) 1 := by
    simpa only [sub_zero] using hg.sub ((hB.scale_low _).scale_low _)
  have ch : Row V a (B.coeff j • H+g.coeff j • A) 0 := by
    simpa only [add_zero] using (hH.scale_low _).add (hA.scale_low _)
  have hz : (g-g.coeff j • ((B.coeff j)⁻¹ • B)).coeff j = 0 := by
    simp [smul_eq_C_mul,ne]
  rw [tilted _ _ _ _ (g.coeff j) (B.coeff j) ne]
  exact ((ca.mul (cg.skip df piv (generated s).one_mem hj
    (by rw [hz];exact (generated s).zero_mem))).add
    ((hB.pinned df piv hj ne).mul (ch.cost df piv (generated s).zero_mem))).mono (by omega)

end
end MultiplicationBudget.KhanSieve

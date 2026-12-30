import RidgeMeasure

namespace Ridge
open Polynomial Finset Lagrange
noncomputable section

theorem conceal {m : ℕ} (hm : m ≠ 0) (n : ℕ) (u : ℕ → ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ n ∧ (m^n:ℕ)*(n.factorial * P.coeff n) = (1:ℚ) ∧
      ∀ i ∈ range n, P.eval (u i) = 0 := by
  let K := Lagrange.nodal (range n) u
  have hn : K.natDegree = n := by unfold K; rw [natDegree_nodal,card_range]
  have hc : K.coeff n = 1 := by rw [←hn]; exact (show K.Monic from nodal_monic).coeff_natDegree
  refine ⟨C (((m^n:ℕ):ℚ)*n.factorial)⁻¹ * K,?_,?_,?_⟩
  · apply le_trans natDegree_mul_le
    rw [natDegree_C,zero_add,hn]
  · rw [coeff_C_mul,hc,mul_one,←mul_assoc]
    exact mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ hm))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  · intro i hi
    rw [eval_mul]
    change _ * (Lagrange.nodal (range n) u).eval (u i) = _
    rw [eval_nodal_at_node hi,mul_zero]

end
end Ridge

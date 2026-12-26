import SecondOriginalTerminal

namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {I E : Type} [Field E] [CharZero E]

/-- At β = 0, the surviving quadratic has leading coefficient −Q²
and the omitted coordinate occurs with coefficient 3Q. -/
theorem terminal_beta_zero {y : I → E} (hy : AlgebraicIndependent ℚ y) (j : I)
    (Q w v u : generated (away y j)) (hq : Q ≠ 0) (d h : E) (hh : h ≠ 0)
    (hz : let W := (w:E) - (Q:E) * d;
          let V := (v:E) + (u:E) * d - (Q:E) * d^2 + y j;
          - (2*(W/(Q:E))^2 + 3*V/(Q:E))*h^2 = 0) :
    Even (Module.finrank ↥(generated y) E) := by
  have hQ : (Q:E) ≠ 0 := (map_ne_zero_iff _ (generated (away y j)).val.injective).mpr hq
  dsimp only at hz
  have hz₀ := neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hh))
  have he : 2*((w:E)-(Q:E)*d)^2 + 3*(Q:E)*((v:E)+(u:E)*d-(Q:E)*d^2+y j) = 0 := by
    calc
      _ = (2*(((w:E)-(Q:E)*d)/(Q:E))^2 +
          3*((v:E)+(u:E)*d-(Q:E)*d^2+y j)/(Q:E)) * (Q:E)^2 := by
          field_simp
      _ = 0 := by rw [hz₀,zero_mul]
  apply terminal_quadratic_even hy j (Q^2) (4*Q*w-3*Q*u) (-(2*w^2+3*Q*v)) (3*Q)
      (pow_ne_zero _ hq) (mul_ne_zero (by norm_num) hq) d
  let φ := (generated (away y j)).val
  change y j * φ (3*Q) = φ (Q^2) * d^2 + φ (4*Q*w-3*Q*u) * d + φ (-(2*w^2+3*Q*v))
  simp only [map_mul,map_ofNat,map_pow,map_sub,map_neg,map_add]
  change y j * (3*(Q:E)) = (Q:E)^2 * d^2 + (4*(Q:E)*(w:E)-3*(Q:E)*(u:E))*d +
    (-(2*(w:E)^2+3*(Q:E)*(v:E)))
  linear_combination he

/-- The alternative β ≠ 0 records twice an integer order. This step
requires that the ratio supplying that order is in the original field. -/
theorem terminal_weight {y : I → E} (hy : AlgebraicIndependent ℚ y) (j : I)
    (Q w v u : generated (away y j)) (hq : Q ≠ 0) (d h β : E) (hh : h ≠ 0)
    (hb : let W := (w:E) - (Q:E) * d;
          let V := (v:E) + (u:E) * d - (Q:E) * d^2 + y j;
          β = - (2*(W/(Q:E))^2 + 3*V/(Q:E))*h^2)
    (e : ℕ) (hm : β ≠ 0 → ∃ r : ℤ, (e:ℤ) = 2*r) :
    Even (e * Module.finrank ↥(generated y) E) := by
  by_cases hz : β=0
  · dsimp only at hb
    exact (terminal_beta_zero hy j Q w v u hq d h hh (hb.symm.trans hz)).mul_left e
  obtain ⟨r,hr⟩ := hm hz
  have he : Even e := by rw [Nat.even_iff];omega
  exact he.mul_right _

#print axioms terminal_beta_zero
#print axioms terminal_weight
end
end MultiplicationBudget.PencilTwist

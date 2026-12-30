import ConicDetect

namespace Conic
open MvPolynomial Finset
noncomputable section
variable {I J : Type*} [Fintype I] {p : ℕ} [Fact p.Prime]

theorem product_survives {Q : MvPolynomial I ℤ} (k : Finset J)
    (L : J → Linear I ℤ) (hq : bent (reduce p Q))
    (hl : ∀ i ∈ k, seen (residue p (L i))) :
    ¬ reduce p (plane Q) ∣ reduce p (∏ i ∈ k, linear (L i)) := by
  rw [reduce_plane,map_prod]
  rintro ⟨G,h⟩
  have e := congrArg (put (reduce p Q) 1 0) h
  rw [map_prod,map_mul,on_chart,zero_mul] at e
  refine (prod_ne_zero_iff.mpr ?_) e
  intro j hj
  rw [reduce_linear,put_linear]
  exact detect hq (hl j hj)

theorem chart_order {N r : ℕ} (k : Finset J) (L : J → Linear I ℤ)
    (F G : MvPolynomial (More I) ℤ) (Q : MvPolynomial I ℤ)
    (key : (N: MvPolynomial (More I) ℤ)*F =
      r*(∏ i ∈ k, linear (L i)) + plane Q*G)
    (hq : bent (reduce p Q))
    (hl : ∀ i ∈ k, seen (residue p (L i)))
    (j : ℕ) (hd : p^j ∣ N) : p^j ∣ r := by
  have h0 : reduce p (plane Q) ≠ 0 := by rw [reduce_plane];exact plane_ne _
  exact prime_power (I:=More I)
    ⟨F,plane Q,_,G,key,h0,product_survives k L hq hl⟩ j hd

end
end Conic

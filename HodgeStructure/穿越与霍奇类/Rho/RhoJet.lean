import RhoSpan

open MvPolynomial Submodule
noncomputable section

namespace DoublePlane

/-- Numerators from two actual quartic parameter directions in the double plane. -/
def mixed : Set Poly :=
  {p | (∃ i j k l : ℕ, i+j ≤ 4 ∧ k+l ≤ 4 ∧
          p = (x*y*word x y z 4 i j)*(x*y*word x y z 4 k l)) ∨
       (∃ l : Fin 3, (l = 0 ∨ l = 1) ∧ ∃ i j : ℕ, i+j ≤ 7 ∧
          p = red l form (word x y z 7 i j))}

theorem product_form (i j : ℕ) (h : i+j ≤ 8) :
    x^2*y^2*word x y z 8 i j ∈ mixed := by
  let a := min i 4
  let b := min j (4-a)
  have ht : a + b ≤ 4 ∧ (i-a) + (j-b) ≤ 4 := by unfold b a; omega
  refine Or.inl ⟨a,b,i-a,j-b,ht.1,ht.2,?_⟩
  have hx : x^i = x^a*x^(i-a) := by rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have hy : y^j = y^b*y^(j-b) := by rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have hz : z^(8-i-j) = z^(4-a-b)*z^(4-(i-a)-(j-b)) := by
    rw [← pow_add]
    congr 1
    unfold b a
    omega
  unfold word
  rw [hx,hy,hz]
  ring

theorem contains : generators ⊆ mixed := by
  rintro p (⟨i,j,h,rfl⟩ | h)
  · exact product_form i j h
  · exact Or.inr h

theorem mixed_degree_twelve (i j k : ℕ) (h : i+j+k=12) :
    x^i*y^j*z^k ∈ span ℚ mixed :=
  span_mono contains (degree_twelve i j k h)

theorem jet_kernel {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Poly →ₗ[ℚ] V)
    (ht : ∀ p ∈ mixed, L p = 0) (i j k : ℕ) (h : i+j+k=12) :
    L (x^i*y^j*z^k) = 0 := by
  have hs : span ℚ mixed ≤ LinearMap.ker L :=
    span_le.mpr fun p hp => LinearMap.mem_ker.mpr (ht p hp)
  exact LinearMap.mem_ker.mp (hs (mixed_degree_twelve i j k h))

end DoublePlane
end
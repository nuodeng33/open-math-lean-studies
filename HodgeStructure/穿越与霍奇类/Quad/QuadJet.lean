import QuadSpan

open MvPolynomial Submodule
noncomputable section
namespace FourEnds

def direction (p : Poly) : Prop :=
  ∃ i j : ℕ, i+j ≤ 2 ∧ p = polar*word x y z 2 i j

theorem direction_eq {p : Poly} (h : direction p) :
    ∃ q : Poly, (∃ i j : ℕ, i+j ≤ 2 ∧ q = word x y z 2 i j) ∧
      ∀ a : ℚ, form + C a*p = (x+y)*z^5 + polar*(x^2+4*y^2 + C a*q) := by
  obtain ⟨i,j,he,rfl⟩ := h
  refine ⟨_,⟨i,j,he,rfl⟩,?_⟩
  intro a
  rw [form_eq]
  ring

def mixed : Set Poly :=
  {p | (∃ a b c d : Poly, direction a ∧ direction b ∧ direction c ∧ direction d ∧
          p = a * (b * (c * d))) ∨
       (∃ l : Fin 3, (l = 0 ∨ l = 1) ∧ ∃ i j : ℕ, i+j ≤ 19 ∧
          p = red l form (word x y z 19 i j))}

theorem split_one (n i j : ℕ) (h : i+j ≤ 2*(n+1)) :
    ∃ a : Poly, ∃ u w : ℕ, direction a ∧ u+w ≤ 2*n ∧
      polar^(n+1)*word x y z (2*(n+1)) i j = a * (polar^n*word x y z (2*n) u w) := by
  let r := min i 2
  let s := min j (2-r)
  have ht : r+s ≤ 2 ∧ i-r + (j-s) ≤ 2*n := by unfold s r; omega
  refine ⟨_,i-r,j-s,⟨r,s,ht.1,rfl⟩,ht.2,?_⟩
  have hx : x^i = x^r*x^(i-r) := by rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have hy : y^j = y^s*y^(j-s) := by rw [← pow_add,Nat.add_sub_of_le (min_le_left _ _)]
  have hz : z^(2*(n+1)-i-j) = z^(2-r-s)*z^(2*n-(i-r)-(j-s)) := by
    rw [← pow_add]
    congr 1
    unfold s r
    omega
  unfold word
  rw [hx,hy,hz,pow_succ]
  ring

theorem product_form (i j : ℕ) (h : i+j ≤ 8) :
    polar^4*word x y z 8 i j ∈ mixed := by
  obtain ⟨a,i₁,j₁,ha,h₁,e₁⟩ := split_one 3 i j h
  obtain ⟨b,i₂,j₂,hb,h₂,e₂⟩ := split_one 2 i₁ j₁ h₁
  obtain ⟨c,i₃,j₃,hc,h₃,e₃⟩ := split_one 1 i₂ j₂ h₂
  refine Or.inl ⟨a,b,c,_,ha,hb,hc,⟨i₃,j₃,h₃,rfl⟩,?_⟩
  change polar^(3+1)*word x y z (2*(3+1)) i j = _
  rw [e₁,e₂,e₃,pow_one]

theorem contains : generators ⊆ mixed := by
  rintro p (⟨i,j,h,rfl⟩ | h)
  · exact product_form i j h
  · exact Or.inr h

theorem mixed_degree (i j k : ℕ) (h : i+j+k=24) :
    x^i*y^j*z^k ∈ span ℚ mixed :=
  span_mono contains (degree_twenty_four i j k h)

theorem jet_kernel {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Poly →ₗ[ℚ] V)
    (ht : ∀ p ∈ mixed, L p = 0) (i j k : ℕ) (h : i+j+k=24) :
    L (x^i*y^j*z^k) = 0 := by
  have hs : span ℚ mixed ≤ LinearMap.ker L :=
    span_le.mpr fun p hp => LinearMap.mem_ker.mpr (ht p hp)
  exact LinearMap.mem_ker.mp (hs (mixed_degree i j k h))

end FourEnds
end
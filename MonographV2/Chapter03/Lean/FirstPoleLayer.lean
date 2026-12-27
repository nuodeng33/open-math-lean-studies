import FirstPoleRed

/-! The even coefficients reduce directly. For an odd coefficient
the chosen parameter is divided out first. Products of two odd
terms then disappear from the even part. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1230000
set_option maxRecDepth 17000

variable {K : Type} [Field K] {V : ValuationSubring K} {τ : K}

def layer (V : ValuationSubring K) (τ : K) (i : ℕ) (x : K) :=
  red V (x/τ^(i%2))

theorem layer_zero (V : ValuationSubring K) (τ : K) (i : ℕ) :
    layer V τ i 0=0 := by rw [layer,zero_div,red_zero]

theorem layer_even (V : ValuationSubring K) (τ : K) {i : ℕ} (hi : i%2=0) (x : K) :
    layer V τ i x=red V x := by rw [layer,hi,pow_zero,div_one]

theorem layer_odd (V : ValuationSubring K) (τ : K) {i : ℕ} (hi : i%2=1) (x : K) :
    layer V τ i x=red V (x/τ) := by rw [layer,hi,pow_one]

theorem rescale_le (hτ : τ ≠ 0) {i : ℕ} {x : K}
    (hx : (parityGrade V.valuation (V.valuation τ)).pure i x) :
    V.valuation (x/τ^(i%2)) ≤ 1 := by
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
  · rw [h,pow_zero,div_one]
    exact hx.1
  rw [h,pow_one,map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (V.valuation.ne_zero_iff.mpr hτ))).mpr (hx.2 h)

theorem layer_add (hτ : τ ≠ 0) {i : ℕ} {x y : K}
    (hx : (parityGrade V.valuation (V.valuation τ)).pure i x)
    (hy : (parityGrade V.valuation (V.valuation τ)).pure i y) :
    layer V τ i (x+y) = layer V τ i x + layer V τ i y := by
  rw [layer,add_div]
  exact red_add (rescale_le hτ hx) (rescale_le hτ hy)

theorem layer_sub (hτ : τ ≠ 0) {i : ℕ} {x y : K}
    (hx : (parityGrade V.valuation (V.valuation τ)).pure i x)
    (hy : (parityGrade V.valuation (V.valuation τ)).pure i y) :
    layer V τ i (x-y) = layer V τ i x - layer V τ i y := by
  rw [layer,sub_div]
  exact red_sub (rescale_le hτ hx) (rescale_le hτ hy)

theorem layer_mul (hτ : τ ≠ 0) (hs : V.valuation τ<1)
    {i j : ℕ} {x y : K}
    (hx : (parityGrade V.valuation (V.valuation τ)).pure i x)
    (hy : (parityGrade V.valuation (V.valuation τ)).pure j y) :
    layer V τ (i+j) (x*y) =
      if i%2=1 ∧ j%2=1 then 0 else layer V τ i x * layer V τ j y := by
  split
  · rename_i h
    rw [layer_even V τ (by omega : (i+j)%2=0)]
    apply (red_vanish (Six.times_bounded V.valuation hx.1 hy.1)).mpr
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy.1).trans_lt ((hx.2 h.1).trans_lt hs)
  · have he : (i+j)%2=i%2+j%2 := by omega
    rw [layer,he,pow_add,←div_mul_div_comm]
    exact red_mul (rescale_le hτ hx) (rescale_le hτ hy)

theorem layer_sum {α : Type} (hτ : τ ≠ 0) (i : ℕ) (s : Finset α) (f : α → K)
    (h : ∀ a ∈ s, (parityGrade V.valuation (V.valuation τ)).pure i (f a)) :
    layer V τ i (∑ a ∈ s, f a)=∑ a ∈ s, layer V τ i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,layer_zero]
  | @insert a s ha ih =>
    have h0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h1 := (parityGrade V.valuation (V.valuation τ)).sum i s f h0
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      layer_add hτ (h a (Finset.mem_insert_self ..)) h1,ih h0]

theorem layer_product (hτ : τ ≠ 0) (hs : V.valuation τ<1)
    {P Q : K[X]} (hp : (parityGrade V.valuation (V.valuation τ)).Good P)
    (hq : (parityGrade V.valuation (V.valuation τ)).Good Q) (n : ℕ) :
    layer V τ n ((P*Q).coeff n)=
    ∑ a ∈ Finset.antidiagonal n, if a.1%2=1 ∧ a.2%2=1 then 0 else
      layer V τ a.1 (P.coeff a.1) * layer V τ a.2 (Q.coeff a.2) := by
  rw [coeff_mul,layer_sum hτ]
  · apply Finset.sum_congr rfl
    intro a ha
    have h : a.1+a.2=n := Finset.mem_antidiagonal.mp ha
    exact h ▸ layer_mul hτ hs (hp a.1) (hq a.2)
  intro a ha
  have h : a.1+a.2=n := Finset.mem_antidiagonal.mp ha
  exact h ▸ (parityGrade V.valuation (V.valuation τ)).mul (hp a.1) (hq a.2)

#print axioms layer_add
#print axioms layer_mul
#print axioms layer_product
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

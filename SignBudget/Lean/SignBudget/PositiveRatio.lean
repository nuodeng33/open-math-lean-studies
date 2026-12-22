module

public import SignBudget.Table

@[expose] public section

/-!
# Positive rational polynomial pairs

For the sparse version the variable is h^(2D), and each polynomial has
degree J. An alternative in the original variable h multiplies both
sides by the same short geometric sum to fill in all missing powers.
-/

set_option autoImplicit false
open Set Filter Topology Polynomial Finset
noncomputable section
namespace SignBudget.Bell

def block (r : ℚ) (D J t : ℕ) (b : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (J+1), ∑ k ∈ range t,
    monomial (k+t*(J-j)) ((r^(D*j^2))⁻¹*b j)

def PositivePair (n : ℕ) (P Q : ℚ[X]) : Prop :=
  P.natDegree = n ∧ Q.natDegree = n ∧
    (∀ j ≤ n, 0 < P.coeff j ∧ 0 < Q.coeff j)

variable {r : ℚ} {D J t : ℕ} {b : ℕ → ℚ}

theorem block_pos (hr : 0 < r) (hb : ∀ j, 0 < b j) (ht : 0 < t)
    {i : ℕ} (hi : i < (J+1)*t) : 0 < (block r D J t b).coeff i := by
  have hj : i/t < J+1 := (Nat.div_lt_iff_lt_mul ht).mpr hi
  have hp (j k : ℕ) : 0 ≤
      ((monomial (k+t*(J-j))) ((r^(D*j^2))⁻¹*b j)).coeff i := by
    rw [coeff_monomial,Finsupp.single_apply]
    have := hb j
    split <;> positivity
  unfold block
  simp_rw [finsetSum_coeff]
  apply sum_pos' (fun j _ => sum_nonneg (fun k _ => hp j k))
  refine ⟨J-i/t,mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),?_⟩
  apply sum_pos' (fun k _ => hp _ k)
  refine ⟨i % t,mem_range.mpr (Nat.mod_lt i ht),?_⟩
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ hj), Nat.mod_add_div, coeff_monomial_same]
  exact mul_pos (by positivity) (hb _)

theorem block_degree (hr : 0 < r) (hb : ∀ j, 0 < b j) (ht : 0 < t) :
    (block r D J t b).natDegree = (J+1)*t-1 := by
  have hp : 0 < (J+1)*t := by positivity
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (block_pos hr hb ht (by omega)).ne'
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  unfold block
  simp_rw [finsetSum_coeff]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k hk
  have hk' := mem_range.mp hk
  have hu := Nat.mul_le_mul_left t (show J-j ≤ J by omega)
  rw [Nat.add_mul,one_mul,Nat.mul_comm J t] at hi
  rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega)]

theorem block_eval (D J t : ℕ) (r : ℚ) (b : ℕ → ℚ) {x h : ℝ}
    (hx : x^t = h^(2*D)) :
    aeval x (block r D J t b) =
      (∑ j ∈ range (J+1), weight r h D J j * (b j : ℝ)) *
        (∑ k ∈ range t, x^k) := by
  unfold block
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [aeval_monomial, eq_ratCast, pow_add,pow_mul x,hx,←pow_mul h]
  unfold weight
  push_cast
  ring

theorem block_ratio (D J : ℕ) (r : ℚ) (b : ℕ → ℚ) {x h : ℝ}
    (ht : 0 < t) (hx : x^t = h^(2*D)) (hp : 0 < x) :
    aeval x (block r D J t b) / aeval x (block r D J t (fun _ => 1)) =
      average J (weight r h D J) (fun j => b j) := by
  rw [block_eval D J t r b hx, block_eval D J t r _ hx]
  have hs : 0 < ∑ k ∈ range t, x^k := sum_pos
    (fun _ _ => by positivity) ⟨0,mem_range.mpr ht⟩
  rw [mul_div_mul_right _ _ hs.ne']
  simp [average]

theorem block_pair (D J : ℕ) (hr : 0 < r) (hb : ∀ j, 0 < b j) (ht : 0 < t) :
    PositivePair ((J+1)*t-1) (block r D J t b) (block r D J t (fun _ => 1)) := by
  have h₁ : ∀ _j : ℕ, (0 : ℚ) < 1 := fun _ => zero_lt_one
  refine ⟨block_degree hr hb ht,block_degree hr h₁ ht,?_⟩
  intro j hj
  have hp : 0 < (J+1)*t := by positivity
  have hj' : j < (J+1)*t := by omega
  exact ⟨block_pos hr hb ht hj', block_pos hr h₁ ht hj'⟩

/-- Degree-J polynomials with strictly positive rational coefficients.
The common argument is the monomial h^(2D). -/
theorem sparse_ratio (m : ℕ) {q c T : ℝ} (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m)
    (hc : 0 < c) (ht : Tendsto (fun h : ℝ => E m (1-h) / h^q) (𝓝[>] 0) (𝓝 c))
    (hT : 1 < T) :
    ∃ (D J : ℕ) (P Q : ℚ[X]), 0 < D ∧ PositivePair J P Q ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        h^q * (aeval (h^(2*D)) P / aeval (h^(2*D)) Q) / E m (1-h) ∈ Icc T⁻¹ T := by
  obtain ⟨r,D,J,b,hr,hD,hb,he⟩ := table m hq hQ hc ht hT
  have hp : 0 < r := zero_lt_one.trans hr
  refine ⟨D,J,block r D J 1 b,block r D J 1 (fun _ => 1),hD,?_,?_⟩
  · simpa using block_pair D J hp hb (by decide : 0 < 1)
  intro h hh hh'
  rw [block_ratio D J r b (by decide : 0 < 1) (pow_one (h^(2*D))) (by positivity)]
  exact he h hh hh'

/-- A direct quotient in h with every coefficient strictly positive. -/
theorem dense_ratio (m : ℕ) {q c T : ℝ} (hq : 1 ≤ q) (hQ : q ≤ (2:ℝ)^m)
    (hc : 0 < c) (ht : Tendsto (fun h : ℝ => E m (1-h) / h^q) (𝓝[>] 0) (𝓝 c))
    (hT : 1 < T) :
    ∃ (n : ℕ) (P Q : ℚ[X]), PositivePair n P Q ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        h^q * (aeval h P / aeval h Q) / E m (1-h) ∈ Icc T⁻¹ T := by
  obtain ⟨r,D,J,b,hr,hD,hb,he⟩ := table m hq hQ hc ht hT
  have hp : 0 < r := zero_lt_one.trans hr
  have h₂ : 0 < 2*D := by positivity
  refine ⟨_,_,_,block_pair D J hp hb h₂,?_⟩
  intro h hh hh'
  rw [block_ratio D J r b h₂ (h := h) rfl hh]
  exact he h hh hh'

end SignBudget.Bell

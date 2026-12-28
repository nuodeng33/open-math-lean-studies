import NodeBound
/-!
# From the two scalar dimension growth estimates to a nonzero double-vanishing element

The input is explicitly labelled. The analytic and geometric hypotheses must be proved for any concrete application.
-/
open Module
noncomputable section
namespace NodeBound

theorem value_cost {m s ha hj count : ℕ} (lengths : count*(3*m+5) ≤ s)
    (gain : 3*ha ≤ s+count) (growth : hj*(m+2) ≤ ha*(m+8)) :
    3*(m+2)*(3*m+5)*hj ≤ (m+8)*(3*m+6)*s := by
  have h1 := Nat.mul_le_mul_right (m+8) lengths
  have h2 := Nat.mul_le_mul_right ((3*m+5)*(m+8)) gain
  have h3 := Nat.mul_le_mul_right (3*(3*m+5)) growth
  linarith only [h1,h2,h3]

theorem layer_cost {m s w v h z r count : ℕ}
    (size : count*(2*m+4) ≤ s)
    (incl : w ≤ v) (first : w+v ≤ h+count) (second : h+v ≤ z+count)
    (sub : z ≤ r) :
    3*w*(m+2) ≤ r*(m+2)+s := by
  have g : 3*w ≤ r+2*count := by omega
  have h1 := Nat.mul_le_mul_right (m+2) g
  linarith only [size,h1]

/-- Dimensions for one of the six successive coordinate images.
The two sums in 'first' and 'second' are scalar product growth hypotheses.
The same upper bound on stabilizer dimension may be used in both. -/
def ScalarGrowth (m s w r : ℕ) : Prop :=
  ∃ v h z count : ℕ, count*(2*m+4) ≤ s ∧ w ≤ v ∧ w+v ≤ h+count ∧
    h+v ≤ z+count ∧ z ≤ r

variable {K G D P : Type} [Field K] [AddCommGroup G] [Module K G]
  [AddCommGroup D] [Module K D] [FiniteDimensional K G]
  [AddCommGroup P] [Module K P] [FiniteDimensional K P]

theorem find_element {m s : ℕ} (hp : finrank K P = (m+8).choose 6)
    (hd : finrank K G = 6*s) (size : 1320*s ≤ (m+4)^6)
    (evalAt : P →ₗ[K] D) (grad : LinearMap.ker evalAt →ₗ[K] G)
    (e : ℕ → G →ₗ[K] D) (sep : ∀ x, (∀ i < 6, e i x = 0) → x = 0)
    (R : Submodule K G) (q : G ≃ₗ[K] Dual K G)
    (orth : ∀ x ∈ R, ∀ w ∈ LinearMap.range grad, q x w = 0)
    (layer : ∀ i < 6, ScalarGrowth m s (finrank K (atStep e grad.range i))
      (finrank K (atStep e R i)))
    {ha count : ℕ} (lengths : count*(3*m+5) ≤ s)
    (triple : 3*ha ≤ s+count)
    (growth : finrank K evalAt.range*(m+2) ≤ ha*(m+8)) :
    ∃ p : LinearMap.ker evalAt, p.val ≠ 0 ∧ grad p = 0 := by
  apply double_zero hp hd size evalAt grad e sep R q orth _
    (value_cost lengths triple growth)
  intro i hi
  obtain ⟨_,_,_,_,hc,hv,h1,h2,hle⟩ := layer i hi
  exact layer_cost hc hv h1 h2 hle

theorem example_bound {N a : ℕ} (h : 10*a ≤ N) :
    1320*(a*(N-a))^3 ≤ N^6 := by
  have h1 : 100*(a*(N-a)) ≤ 9*N^2 := by
    have he : a+(N-a)=N := Nat.add_sub_of_le (by omega)
    have hm : 9*a ≤ N-a := by omega
    have hh := Nat.mul_le_mul_right (9*(N-a)-a) hm
    have hs := Nat.sub_add_cancel (show a ≤ 9*(N-a) by omega)
    have h2 := congrArg (fun x : ℕ => x^2) he
    have h3 := congrArg (fun x : ℕ => x*(N-a)) hs
    have h4 := congrArg (fun x : ℕ => x*a) hs
    linarith only [h2,h3,h4,hh]
  have h2 := Nat.pow_le_pow_left h1 3
  linarith only [h2, Nat.zero_le (N^6)]

end NodeBound

import PoolMix

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TiltChoice
variable {Q : Matrix ι ι ℤ}
variable {κ : Type*} [Fintype κ] {p : κ → ℚ} {z : κ → ι → ℤ}

def coefs (Q : Matrix ι ι ℤ) (p : κ → ℚ) (z : κ → ι → ℤ) :=
   ∀ i j, ∑ k, p k * ((z k i : ℚ) * z k j) = (Q i j : ℚ)

omit [DecidableEq ι] [Fintype ι] in
theorem matrix_mix (h : coefs Q p z) : ∑ k, (p k : ℝ) • toR (outer (z k)) = toR Q := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    toR,Matrix.map_apply,outer]
  change ∑ c, (p c : ℝ) * ((z c i * z c j : ℤ) : ℝ) = ((Q i j : ℤ) : ℝ)
  exact_mod_cast h i j

omit [DecidableEq ι] in
theorem joint_value (h : coefs Q p z) (x : ι → ℝ) :
    cost (toR Q) x = ∑ k, (p k : ℝ) * (castVec (z k) ⬝ᵥ x)^2 := by
  rw [← matrix_mix h]
  unfold cost
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←square]
  rfl

omit [DecidableEq ι] in
theorem joint_price {τ : Type*} [Fintype τ] (h : coefs Q p z) (A : Matrix τ ι ℝ) :
    (A * toR Q * Aᵀ).trace =
    ∑ k, (p k : ℝ) * ((A *ᵥ castVec (z k)) ⬝ᵥ (A *ᵥ castVec (z k))) := by
  rw [←matrix_mix h]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,outer_price]

theorem universal (hp : (toR Q).PosSemidef) (hn : Q ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → ι → ℤ) (p : κ → ℚ),
    (∀ k, z k ≠ 0) ∧ (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    coefs Q p z ∧
    (∀ x, toR Q *ᵥ x = 0 → ∀ k, castVec (z k) ⬝ᵥ x = 0) ∧
    (∀ x, cost (toR Q) x = ∑ k, (p k : ℝ) * (castVec (z k) ⬝ᵥ x)^2) ∧
    ∀ (τ : Type) (_ : Fintype τ) (A : Matrix τ ι ℝ), (A * toR Q * Aᵀ).trace =
    ∑ k, (p k : ℝ) * ((A *ᵥ castVec (z k)) ⬝ᵥ (A *ᵥ castVec (z k))) := by
  obtain ⟨K,fin,v,a,hz,ha,hs,hm,h⟩ := exact_pool hp hn
  exact ⟨K,fin,v,a,hz,ha,hs,hm,h,joint_value hm,fun _ _ A => joint_price hm A⟩

end
end TestCost

import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rational choice of phase for surviving coefficients. If there
is a unit of weight prime to the chosen order two or three, its ratio
with the pivot gives an original-field scale. Otherwise all surviving
weights are multiples of the pivot order. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 20000

variable {E K Γ : Type} [Field E] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (φ : E →+* K) {ρ : K} {n : ℕ}

def Descends (ρ δ : K) := v δ=1 ∧ ∀ (z : E) (k : ℕ),
  v (ρ^k*φ z)=1 → ∃ u : E, φ u=(δ*ρ)^k*φ z

theorem original_scale {u z : E} {k : ℕ} (hρ : ρ≠0) (e : ρ^n*φ u=1)
    (hz : v (ρ^k*φ z)=1) (h : (∃ m,k=n*m+1) ∨ (∃ m,k+1=n*m)) :
    ∃ t : E, v (φ t)=v ρ := by
  have inv : (φ u)⁻¹=ρ^n := (eq_inv_of_mul_eq_one_left e).symm
  rcases h with ⟨m,rfl⟩|⟨m,hm⟩
  · have hzn : φ z≠0 := by
      intro a
      rw [a,mul_zero,map_zero] at hz
      exact zero_ne_one hz
    have hu : φ u=(ρ^n)⁻¹ := by rw [←inv,inv_inv]
    refine ⟨u^m/z,?_⟩
    have a : φ (u^m/z)=ρ*(ρ^(n*m+1)*φ z)⁻¹ := by
      rw [map_div₀,map_pow,hu,pow_succ,pow_mul]
      field_simp
      rw [one_div,inv_pow,inv_mul_cancel₀ (pow_ne_zero m (pow_ne_zero n hρ))]
    rw [a,map_mul,map_inv₀,hz,inv_one,mul_one]
  · refine ⟨z*(u⁻¹)^m,?_⟩
    rw [map_mul,map_pow,map_inv₀,inv,←pow_mul,←hm,pow_succ,
      show φ z*(ρ^k*ρ)=ρ*(ρ^k*φ z) by ring,map_mul,hz,mul_one]

theorem choose_phase {u : E} (hρ : ρ≠0) (hn : n=2 ∨ n=3)
    (e : ρ^n*φ u=1) : ∃ δ, Descends v φ ρ δ := by
  by_cases eq : ∃ t : E, v (φ t)=v ρ
  · obtain ⟨t,ht⟩ := eq
    refine ⟨φ t/ρ,?_,?_⟩
    · rw [map_div₀,ht,div_self (v.ne_zero_iff.mpr hρ)]
    · intro z k _
      exact ⟨t^k*z,by rw [map_mul,map_pow,div_mul_cancel₀ _ hρ]⟩
  refine ⟨1,map_one _,?_⟩
  intro z k hz
  have hd : n ∣ k := by
    by_contra h
    apply eq
    apply original_scale v φ hρ e hz
    rcases hn with rfl|rfl
    · left
      exact ⟨k/2,by omega⟩
    · by_cases one : k%3=1
      · exact Or.inl ⟨k/3,by omega⟩
      exact Or.inr ⟨k/3+1,by omega⟩
  obtain ⟨m,rfl⟩ := hd
  refine ⟨(u⁻¹)^m*z,?_⟩
  rw [one_mul,map_mul,map_pow,map_inv₀,←eq_inv_of_mul_eq_one_left e,pow_mul]

#print axioms original_scale
#print axioms choose_phase
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

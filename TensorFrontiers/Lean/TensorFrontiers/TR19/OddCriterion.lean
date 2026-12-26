module

public import TensorFrontiers.TR19.Rigidity.Completion
public import TensorFrontiers.TR19.Hurwitz

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix
open scoped Classical

namespace TensorFrontiers.TR19


open Square Pencil

variable {k p : ℕ}

theorem rescale (A : Family k p) {b : ℝ} (h : Controls A (b ^ 2)) (hb : 0 < b) :
    Controls (b⁻¹ • A) 1 ∧ weight (b⁻¹ • A) = (b ^ 2)⁻¹ * weight A := by
  constructor
  · intro x hx y
    have he : combine (b⁻¹ • A) x = b⁻¹ • combine A x := by
      simp [combine,Finset.smul_sum,smul_smul,mul_comm]
    rw [he, Matrix.vecMul_smul,vecSq_smul,inv_pow,one_mul,inv_mul_le_iff₀ (by positivity)]
    exact h x hx y
  simp only [weight,matSq,vecSq,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,
    mul_pow,inv_pow,Finset.mul_sum]

theorem sharp_witness (hk : 0 < k) (hp : Odd p)
    (ht : tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1)) :
    ∃ A : Family k p, Controls A 1 ∧ weight A = k * (p - 1 : ℝ) + 1 := by
  have hn := Square.dims_pos hk hp.pos
  obtain ⟨T,hu,hm⟩ := tau_attained _ hn
  obtain ⟨A,rfl⟩ := exists_family T
  rw [frobSq_tensor] at hu
  have ha := controls_spectral hk hp.pos A
  rw [hm] at ha
  obtain ⟨h,hW⟩ := rescale A ha (tau_pos _ hn)
  refine ⟨_,h,?_⟩
  rw [hW,hu,mul_one,ht,div_pow,one_pow,Real.sq_sqrt (limit_pos k hp.pos).le,one_div,inv_inv]

/-- Exact criterion for sharpness of the odd-square bound. -/
theorem tau_odd_iff_neighbor (k p : ℕ) (hk : 0 < k) (hp : Odd p) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) ↔
      HRAdmissible k (p - 1) ∨ HRAdmissible k (p + 1) := by
  refine ⟨fun ht => ?_, tau_odd_of_hrAdmissible _ _ hk hp⟩
  by_cases hk2 : 2 ≤ k
  · obtain ⟨A,hA,hw⟩ := sharp_witness hk hp ht
    exact Rigidity.sharp_requires_neighbor hk2 hp hA hw
  have he : k = 1 := by omega
  subst k
  exact Or.inl (one_dvd _)

theorem tau_odd_sharp_iff (k p : ℕ) (hk : 0 < k) (hp : Odd p) (hp2 : 2 ≤ p) :
    tau ![k,p,p] = 1 / Real.sqrt (k * (p - 1 : ℝ) + 1) ↔
      k ≤ max (rho (p-1)) (rho (p+1)) := by
  rw [tau_odd_iff_neighbor k p hk hp,hrAdmissible_iff _ _ (by omega : 0 < p-1),
    hrAdmissible_iff _ _ (by omega : 0 < p+1),le_max_iff]

theorem tau_odd_strict (k p : ℕ) (hk : 0 < k) (hp : Odd p) (hp2 : 2 ≤ p)
    (h : max (rho (p-1)) (rho (p+1)) < k) :
    1 / Real.sqrt (k * (p - 1 : ℝ) + 1) < tau ![k,p,p] :=
  lt_of_le_of_ne (tau_odd_lower _ _ hk hp)
    (fun he => h.not_ge ((tau_odd_sharp_iff k p hk hp hp2).mp he.symm))

end TensorFrontiers.TR19

module

public import TensorFrontiers.TR19.Reduction.Signs
public import TensorFrontiers.TR19.Rigidity.Frames

/-! The energy above the singular matrix allowance is a single square at equality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

def gain (b : ℝ) (A : Family k p) (x : V k) : ℝ :=
  matSq (combine A x) - (p - 1 : ℝ) * b * vecSq x

def Tight (A : Family k p) : Prop :=
  Controls A 1 ∧ weight A = k * (p - 1 : ℝ) + 1

theorem gain_quad (b : ℝ) (A : Family k p) : Quadratic (gain b A) := by
  have h (i j : Fin p) : Quadratic (fun x => (combine A x i j)^2) := by
    apply Quadratic.sq (fun x => combine A x i j)
    intro x y t
    rw [combine_add,combine_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hr (i : Fin p) : Quadratic (fun x => vecSq (combine A x i)) :=
    Quadratic.sum (s := fun j x => (combine A x i j)^2) (h i)
  exact (Quadratic.sum (s := fun i x => vecSq (combine A x i)) hr).sub
    (Quadratic.vs.mul _)

theorem mat_smul (B : Matrix (Fin p) (Fin p) ℝ) (r : ℝ) :
    matSq (r • B) = r ^ 2 * matSq B := by
  simp only [matSq,vecSq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem control_all {A : Family k p} {b : ℝ} (h : Controls A b) (x : V k) :
    Bound (combine A x) (b * vecSq x) := by
  by_cases hx : x = 0
  · simp [hx,Bound,combine,vecSq]
  obtain ⟨r,u,_,hu,rfl⟩ := unit_scale x hx
  intro y
  rw [combine_smul,Matrix.vecMul_smul,vecSq_smul,vecSq_smul, hu, mul_one]
  have hh := mul_le_mul_of_nonneg_left (h u hu y) (sq_nonneg r)
  exact hh.trans_eq (by ring)

theorem gain_bound {A : Family k p} {b : ℝ} (h : Controls A b)
    (x : V k) : gain b A x ≤ b * vecSq x := by
  have hb := matSq_le (control_all h x)
  unfold gain
  linarith only [hb]

theorem gain_trace {A : Family k p} {b : ℝ} (hp : Odd p) (hb : 0 ≤ b)
    (h : Controls A b) : ∑ i, gain b A (basis i) ≤ b := by
  have he (i : Fin k) : combine A (basis i) = A i := combine_basis A i
  simp only [gain, he, vs_basis, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht := weight_le_odd hp hb A h
  unfold weight at ht
  linarith only [ht]

theorem gain_rank {A : Family k p} (hp : Odd p) {b : ℝ}
    (h : Controls A b) (hn : ∀ x, 0 ≤ gain b A x)
    {z : V k} (hz : vecSq z = b) (he : gain b A z = b * b)
    (v : V k) : gain b A v = (z ⬝ᵥ v)^2 := by
  subst b
  exact (gain_quad _ A).square_of_trace z hn (gain_bound h) he
    (gain_trace hp (vs_nonneg z) h) v

theorem Tight.nonneg {A : Family k p} (hp : Odd p) (h : Tight A)
    (v : V k) : 0 ≤ gain 1 A v := by
  by_cases hv : v = 0
  · rw [hv, (gain_quad _ _).zero]
  obtain ⟨r,x,_,hx,rfl⟩ := unit_scale v hv
  rw [(gain_quad _ _).smul]
  apply mul_nonneg (sq_nonneg _)
  let u := WithLp.toLp 2 x
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Rigidity.sq_vec, one_pow]
    exact hx
  rw [gain, hx, mul_one, mul_one]
  exact sub_nonneg.mpr (Rigidity.slice_floor hp h.1 h.2 u hu)

theorem Tight.axis (hk : 0 < k) (hp : Odd p) {A : Family k p}
    (h : Tight A) :
    ∃ z : V k, vecSq z = 1 ∧ ∀ v, gain 1 A v = (z ⬝ᵥ v)^2 := by
  obtain ⟨z,hz,he⟩ := Square.exists_full_slice hk hp A h.1 h.2
  refine ⟨z,hz,gain_rank hp h.1 (h.nonneg hp) hz ?_⟩
  rw [gain, he, hz]
  ring

end Reduction

end TensorFrontiers.TR19

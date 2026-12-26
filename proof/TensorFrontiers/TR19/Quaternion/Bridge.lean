module

public import TensorFrontiers.TR19.Model
public import TensorFrontiers.TR19.Quaternion.Bounds

/-!
# Square slices as tensors in the original ratio problem

The coefficient vector contracts the first axis, leaving a bilinear form.
Unit bounds on that form are equivalent to squared operator bounds on the
first-mode contractions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open scoped Matrix

variable {k p : ℕ}

namespace Square

open Pencil

private def indices (k p : ℕ) : Fin k × Fin p × Fin p ≃ Index ![k,p,p] :=
  ((Equiv.refl (Fin k)).prodCongr
    (piFinTwoEquiv (fun i => Fin (![p,p] i))).symm).trans
      (Fin.consEquiv (fun i => Fin (![k,p,p] i)))

private def inputs (k p : ℕ) :
    (Fin k → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) ≃ Inputs ![k,p,p] :=
  ((Equiv.refl (Fin k → ℝ)).prodCongr
    (piFinTwoEquiv (fun i => Fin (![p,p] i) → ℝ)).symm).trans
      (Fin.consEquiv (fun i => Fin (![k,p,p] i) → ℝ))

/-- Unfold the family of square slices into a tensor. -/
def tensor (A : Family k p) : Tensor ![k,p,p] :=
  fun i => A (i 0) (i 1) (i 2)

theorem exists_family (T : Tensor ![k,p,p]) :
    ∃ A : Family k p, T = tensor A := by
  refine ⟨fun i => Matrix.of fun j l => T (indices k p (i,j,l)), ?_⟩
  funext a
  exact congrArg T ((indices k p).apply_symm_apply a).symm

theorem frobSq_tensor (A : Family k p) : frobSq ![k,p,p] (tensor A) = weight A := by
  unfold frobSq
  rw [← (indices k p).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem unit_inputs (v : Fin k → ℝ) (x y : Fin p → ℝ) :
    unitInputs ![k,p,p] (inputs k p (v,x,y)) ↔ vecSq v = 1 ∧ vecSq x = 1 ∧ vecSq y = 1 := by
  unfold unitInputs
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

private theorem contraction (A : Family k p) (v : Fin k → ℝ) (x y : Fin p → ℝ) :
    contract ![k,p,p] (tensor A) (inputs k p (v,x,y)) = (x ᵥ* combine A v) ⬝ᵥ y := by
  unfold contract combine
  rw [← (indices k p).sum_comp, Fintype.sum_prod_type, Matrix.vecMul_sum, sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]
  simp_rw [Fin.prod_univ_three]
  change ∑ l, ∑ j, A i j l * (v i * x j * y l) = _
  simp only [dotProduct, Matrix.vecMul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dims_pos (hk : 0 < k) (hp : 0 < p) : ∀ i, 0 < ![k,p,p] i :=
  Fin.forall_fin_succ.mpr ⟨hk, Fin.forall_fin_two.mpr ⟨hp, hp⟩⟩

theorem controls_spectral (hk : 0 < k) (hp : 0 < p) (A : Family k p) :
    Controls A (spectral ![k,p,p] (tensor A) ^ 2) := by
  intro v hv
  apply bound_of_dot _ (sq_nonneg _)
  intro x y hx hy
  have hu := (unit_inputs v x y).mpr ⟨hv,hx,hy⟩
  have h := abs_contract_le_spectral _ (dims_pos hk hp) (tensor A) _ hu
  rw [contraction] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem spectral_le_one (hk : 0 < k) (hp : 0 < p) {A : Family k p} (h : Controls A 1) :
    spectral ![k,p,p] (tensor A) ≤ 1 := by
  obtain ⟨u,hu,heq⟩ := spectral_attained _ (dims_pos hk hp) (tensor A)
  obtain ⟨⟨v,x,y⟩,rfl⟩ := (inputs k p).surjective u
  obtain ⟨hv,hx,hy⟩ := (unit_inputs v x y).mp hu
  rw [contraction] at heq
  have hbound := h v hv x
  rw [hx, one_mul] at hbound
  rw [← heq, ← sq_le_one_iff_abs_le_one]
  calc
    _ ≤ vecSq (x ᵥ* combine A v) * vecSq y :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ y
    _ ≤ 1 := by rw [hy, mul_one]; exact hbound

theorem frobSq_le_odd (hk : 0 < k) (hp : Odd p) (T : Tensor ![k,p,p]) :
    frobSq ![k,p,p] T ≤ (k * (p - 1 : ℝ) + 1) * spectral ![k,p,p] T ^ 2 := by
  obtain ⟨A,rfl⟩ := exists_family T
  rw [frobSq_tensor]
  exact weight_le_odd hp (sq_nonneg _) A (controls_spectral hk hp.pos A)

theorem limit_pos (k : ℕ) (hp : 0 < p) : 0 < k * (p - 1 : ℝ) + 1 := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) zero_lt_one

theorem tau_upper (hk : 0 < k) (hp : 0 < p) {A : Family k p} {D : ℝ}
    (hD : 0 < D) (hA : Controls A 1) (hw : weight A = D) :
    tau ![k,p,p] ≤ 1 / Real.sqrt D := by
  have h := (tau_isGreatest _ (dims_pos hk hp)).1 (tensor A)
  rw [frobSq_tensor, hw] at h
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hD)).mpr (h.trans (spectral_le_one hk hp hA))

end Square

/-- A dimension bound for every positive number of odd square slices. -/
theorem tau_odd_lower (k p : ℕ) (hk : 0 < k) (hp : Odd p) :
    1 / Real.sqrt (k * (p - 1 : ℝ) + 1) ≤ tau ![k,p,p] := by
  have hn := Square.dims_pos hk hp.pos
  have hc := Square.limit_pos k hp.pos
  have hr := Real.sqrt_pos.mpr hc
  obtain ⟨T,hT,heq⟩ := tau_attained _ hn
  have h := Square.frobSq_le_odd hk hp T
  rw [hT, heq] at h
  apply (div_le_iff₀ hr).mpr
  apply (sq_le_sq₀ zero_le_one (mul_nonneg (tau_pos _ hn).le hr.le)).mp
  rwa [one_pow, mul_pow, Real.sq_sqrt hc.le, mul_comm]

end TensorFrontiers.TR19

module

public import TensorFrontiers.TR19.Small.Table

/-! A normalized matrix family and the squared ratio threshold in the original tensor coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Small

variable {k p q : ℕ}

private def indices (k p q : ℕ) : Fin k × Fin p × Fin q ≃ Index ![k,p,q] :=
  ((Equiv.refl (Fin k)).prodCongr
    (piFinTwoEquiv (fun i => Fin (![p,q] i))).symm).trans
      (Fin.consEquiv (fun i => Fin (![k,p,q] i)))

private def inputs (k p q : ℕ) :
    (Fin k → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) ≃ Inputs ![k,p,q] :=
  ((Equiv.refl (Fin k → ℝ)).prodCongr
    (piFinTwoEquiv (fun i => Fin (![p,q] i) → ℝ)).symm).trans
      (Fin.consEquiv (fun i => Fin (![k,p,q] i) → ℝ))

theorem exists_family (T : Tensor ![k,p,q]) :
    ∃ A : Table k p q, T = asTensor A := by
  refine ⟨fun i => Matrix.of fun j l => T (indices k p q (i,j,l)), ?_⟩
  funext a
  exact congrArg T ((indices k p q).apply_symm_apply a).symm

theorem frobSq_tensor (A : Table k p q) : frobSq ![k,p,q] (asTensor A) = mass A := by
  unfold frobSq
  rw [← (indices k p q).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem unit_inputs (v : Fin k → ℝ) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    unitInputs ![k,p,q] (inputs k p q (v,x,y)) ↔ vecSq v = 1 ∧ vecSq x = 1 ∧ vecSq y = 1 := by
  unfold unitInputs
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

private theorem contraction (A : Table k p q) (v : Fin k → ℝ) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    contract ![k,p,q] (asTensor A) (inputs k p q (v,x,y)) = (x ᵥ* slice A v) ⬝ᵥ y := by
  unfold contract slice
  rw [← (indices k p q).sum_comp, Fintype.sum_prod_type, Matrix.vecMul_sum, sum_dotProduct]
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

theorem dims_pos (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) : ∀ i, 0 < ![k,p,q] i :=
  Fin.forall_fin_succ.mpr ⟨hk, Fin.forall_fin_two.mpr ⟨hp, hq⟩⟩

theorem controls_spectral (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (A : Table k p q) :
    ∀ v, vecSq v = 1 → Bound (slice A v) (spectral ![k,p,q] (asTensor A) ^ 2) := by
  intro v hv
  apply bound_of_dot _ (sq_nonneg _)
  intro x y hx hy
  have hu := (unit_inputs v x y).mpr ⟨hv,hx,hy⟩
  have h := abs_contract_le_spectral _ (dims_pos hk hp hq) (asTensor A) _ hu
  rw [contraction] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem spectral_le_one (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) {A : Table k p q} (h : Feasible A) :
    spectral ![k,p,q] (asTensor A) ≤ 1 := by
  obtain ⟨u,hu,heq⟩ := spectral_attained _ (dims_pos hk hp hq) (asTensor A)
  obtain ⟨⟨v,x,y⟩,rfl⟩ := (inputs k p q).surjective u
  obtain ⟨hv,hx,hy⟩ := (unit_inputs v x y).mp hu
  rw [contraction] at heq
  have hbound := h v x
  rw [hv, hx, one_mul] at hbound
  rw [← heq, ← sq_le_one_iff_abs_le_one]
  calc
    _ ≤ vecSq (x ᵥ* slice A v) * vecSq y :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ y
    _ ≤ 1 := by rw [hy, mul_one]; exact hbound

theorem slice_smul (A : Table k p q) (r : ℝ) (v : Fin k → ℝ) :
    slice A (r • v) = r • slice A v := by
  simp [slice,Finset.smul_sum,smul_smul]

theorem scaled {A : Table k p q} {s : ℝ} (hs : 0 < s)
    (h : ∀ v, vecSq v = 1 → Bound (slice A v) (s^2)) : Feasible (s⁻¹ • A) := by
  intro v x
  by_cases hz : v = 0
  · simp [hz,vecSq,slice]
  have hp : 0 < vecSq v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let t := Real.sqrt (vecSq v)
  have ht : t ^ 2 = vecSq v := Real.sq_sqrt hp.le
  have hn : t ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have H := h (t⁻¹ • v) (by rw [vecSq_smul, inv_pow, ht,inv_mul_cancel₀ hp.ne']) x
  have he : slice (s⁻¹ • A) v = s⁻¹ • slice A v := by
    unfold slice
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (v i) s⁻¹ (A i))
  rw [slice_smul,Matrix.vecMul_smul,vecSq_smul, inv_pow] at H
  rw [he,Matrix.vecMul_smul,vecSq_smul, inv_pow]
  apply (inv_mul_le_iff₀ (sq_pos_of_pos hs)).mpr
  rw [← mul_assoc, mul_comm (s^2), mul_assoc,← ht]
  exact (inv_mul_le_iff₀ (sq_pos_of_ne_zero hn)).mp H

theorem mass_smul (A : Table k p q) (r : ℝ) :
    mass (r • A) = r^2 * mass A := by
  simp [mass,matSq,vecSq,mul_pow,Finset.mul_sum]

theorem exact_of_bound (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) {D : ℝ}
    (hD : 0 < D) (hb : ∀ A : Table k p q, Feasible A → mass A ≤ D)
    (hx : ∃ A : Table k p q, Feasible A ∧ mass A = D) :
    tau ![k,p,q] = 1 / Real.sqrt D := by
  have hn := dims_pos hk hp hq
  have hr := Real.sqrt_pos.mpr hD
  apply le_antisymm
  · obtain ⟨A,ha,he⟩ := hx
    have h := (tau_isGreatest _ hn).1 (asTensor A)
    rw [frobSq_tensor,he] at h
    exact (le_div_iff₀ hr).mpr (h.trans (spectral_le_one hk hp hq ha))
  have ht := tau_pos _ hn
  obtain ⟨T,hT,he⟩ := tau_attained _ hn
  obtain ⟨A,rfl⟩ := exists_family T
  rw [frobSq_tensor] at hT
  have hs := controls_spectral hk hp hq A
  rw [he] at hs
  have heq := hb _ (scaled ht hs)
  rw [mass_smul, hT, mul_one, inv_pow] at heq
  apply (div_le_iff₀ hr).mpr
  apply (sq_le_sq₀ zero_le_one (mul_nonneg ht.le hr.le)).mp
  rw [one_pow,mul_pow,Real.sq_sqrt hD.le]
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos ht)).mp heq

end TensorFrontiers.TR19.Small

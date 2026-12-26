module

public import TensorFrontiers.TR19.Odd.Binary
public import TensorFrontiers.TR19.Odd.Blocks

/-!
# TR-19. Sharp ratios for binary modes followed by two matrix dimensions

For real tensors of shape `![2,p,q]`, with `0 < p ≤ q`, the squared reciprocal
ratio is `2p` except for odd square slices, where it is `2p - 1`. The binary
recurrence extends the formula to any positive number of binary modes.

For the known odd square and even cases, see Li, Nakatsukasa, Soma and
Uschmajew, *On orthogonal tensors and best rank-one approximation ratio*,
§2, (2.2)–(2.3) and footnote 1, https://arxiv.org/abs/1707.02569.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open scoped Matrix

variable {p q : ℕ}

namespace Pencil

private def indices (p q : ℕ) : Index ![p,q] ≃ Fin p × Fin q :=
  piFinTwoEquiv (fun i => Fin (![p,q] i))

private def vectors (p q : ℕ) : Inputs ![p,q] ≃ (Fin p → ℝ) × (Fin q → ℝ) :=
  piFinTwoEquiv (fun i => Fin (![p,q] i) → ℝ)

/-- A matrix as a tensor with two modes. -/
def toTensor (A : Matrix (Fin p) (Fin q) ℝ) : Tensor ![p,q] :=
  fun i => A (i 0) (i 1)

private theorem exists_matrix (T : Tensor ![p,q]) :
    ∃ A : Matrix (Fin p) (Fin q) ℝ, T = toTensor A := by
  refine ⟨Matrix.of fun i j => T ((indices p q).symm (i,j)), ?_⟩
  funext a
  exact congrArg T ((indices p q).symm_apply_apply a).symm

private theorem sq_matrix (A : Matrix (Fin p) (Fin q) ℝ) :
    frobSq ![p,q] (toTensor A) = matSq A := by
  unfold frobSq
  rw [← (indices p q).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem unit_vectors (x : Fin p → ℝ) (y : Fin q → ℝ) :
    unitInputs ![p,q] ((vectors p q).symm (x,y)) ↔ vecSq x = 1 ∧ vecSq y = 1 := by
  unfold unitInputs
  rw [Fin.forall_fin_two]
  rfl

private theorem contract_matrix (A : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) (y : Fin q → ℝ) :
    contract ![p,q] (toTensor A) ((vectors p q).symm (x,y)) = (x ᵥ* A) ⬝ᵥ y := by
  unfold contract
  rw [← (indices p q).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fin.prod_univ_two]
  change ∑ j, ∑ i, A i j * (x i * y j) = _
  simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The first slice is `A`, the second is `B`. -/
def slices (A B : Matrix (Fin p) (Fin q) ℝ) : Tensor ![2,p,q] :=
  Binary.pair ![p,q] (toTensor A) (toTensor B)

theorem exists_slices (T : Tensor ![2,p,q]) :
    ∃ A B : Matrix (Fin p) (Fin q) ℝ, T = slices A B := by
  obtain ⟨U,V,rfl⟩ := Binary.exists_pair ![p,q] T
  obtain ⟨A,rfl⟩ := exists_matrix U
  obtain ⟨B,rfl⟩ := exists_matrix V
  exact ⟨A,B,rfl⟩

theorem sq_slices (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobSq ![2,p,q] (slices A B) = matSq A + matSq B := by
  exact (Binary.frobSq_pair ![p,q] _ _).trans (congrArg₂ (· + ·) (sq_matrix A) (sq_matrix B))

private theorem contract_slices (A B : Matrix (Fin p) (Fin q) ℝ)
    (v : Fin 2 → ℝ) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    contract (binary ![p,q]) (slices A B) (Binary.args ![p,q] (v,(vectors p q).symm (x,y))) =
      (x ᵥ* (v 0 • A + v 1 • B)) ⬝ᵥ y := by
  unfold slices
  rw [Binary.contract_pair, contract_matrix, contract_matrix, Matrix.vecMul_add,
    Matrix.vecMul_smul, Matrix.vecMul_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
  rfl

theorem dims_pos (hp : 0 < p) (hq : 0 < q) : ∀ i, 0 < ![p,q] i :=
  Fin.forall_fin_two.mpr ⟨hp, hq⟩

theorem bound_slices (hp : 0 < p) (hq : 0 < q) (A B : Matrix (Fin p) (Fin q) ℝ)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    Bound (a • A + b • B) (spectral ![2,p,q] (slices A B) ^ 2) := by
  apply bound_of_dot _ (sq_nonneg _)
  intro x y hx hy
  have hu := (Binary.unit_args ![p,q] ![a,b] _).mpr
    ⟨hab, (unit_vectors x y).mpr ⟨hx,hy⟩⟩
  have h := abs_contract_le_spectral _ (binary_pos _ (dims_pos hp hq)) (slices A B) _ hu
  rw [contract_slices] at h
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

theorem spectral_slices_le (hp : 0 < p) (hq : 0 < q) (A B : Matrix (Fin p) (Fin q) ℝ)
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → Bound (a • A + b • B) 1) :
    spectral ![2,p,q] (slices A B) ≤ 1 := by
  obtain ⟨u,hu,heq⟩ := spectral_attained _ (binary_pos _ (dims_pos hp hq)) (slices A B)
  obtain ⟨⟨v,z⟩,rfl⟩ := (Binary.args ![p,q]).surjective u
  obtain ⟨⟨x,y⟩,rfl⟩ := (vectors p q).symm.surjective z
  obtain ⟨hv,hxy⟩ := (Binary.unit_args _ _ _).mp hu
  obtain ⟨hx,hy⟩ := (unit_vectors x y).mp hxy
  rw [contract_slices] at heq
  have hbound := h _ _ hv x
  rw [hx, one_mul] at hbound
  rw [← heq, ← sq_le_one_iff_abs_le_one]
  calc
    _ ≤ vecSq (x ᵥ* (v 0 • A + v 1 • B)) * vecSq y :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ y
    _ ≤ 1 := by rw [hy, mul_one]; exact hbound

theorem capacity_pos (hp : 0 < p) (q : ℕ) : 0 < capacity p q := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold capacity
  split <;> linarith

/-- The uniform inequality, with the sharp coefficient when `p ≤ q`. -/
theorem frobSq_le (hp : 0 < p) (hq : 0 < q) (T : Tensor ![2,p,q]) :
    frobSq ![2,p,q] T ≤ capacity p q * spectral ![2,p,q] T ^ 2 := by
  obtain ⟨A,B,rfl⟩ := exists_slices T
  rw [sq_slices]
  exact capacity_bound A B (bound_slices hp hq A B)

/-- An unnormalized extremizer obtained from real two-dimensional blocks. -/
theorem witness (hp : 0 < p) (hpq : p ≤ q) :
    ∃ T : Tensor ![2,p,q], frobSq ![2,p,q] T = capacity p q ∧ spectral ![2,p,q] T ≤ 1 := by
  obtain ⟨A,B,hsq,hbound⟩ := exists_blocks hpq
  exact ⟨slices A B, (sq_slices A B).trans hsq,
    spectral_slices_le hp (hp.trans_le hpq) A B hbound⟩

end Pencil

open Pencil

/-- Exact value for one binary mode and ordered matrix dimensions. -/
theorem tau_two (p q : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
    tau ![2,p,q] = 1 / Real.sqrt (capacity p q) := by
  have hq := hp.trans_le hpq
  have hn : ∀ i, 0 < ![2,p,q] i := binary_pos _ (dims_pos hp hq)
  have hc := capacity_pos hp q
  have hr := Real.sqrt_pos.mpr hc
  apply le_antisymm
  · obtain ⟨T,hT,hbound⟩ := witness hp hpq
    have h := (tau_isGreatest _ hn).1 T
    rw [hT] at h
    exact (le_div_iff₀ hr).mpr (h.trans hbound)
  · obtain ⟨T,hT,heq⟩ := tau_attained _ hn
    have h := frobSq_le hp hq T
    rw [hT, heq] at h
    apply (div_le_iff₀ hr).mpr
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (tau_pos _ hn).le hr.le)).mp
    rwa [one_pow, mul_pow, Real.sq_sqrt hc.le, mul_comm]

/-- Odd square slices lose exactly one unit of squared Frobenius norm. -/
theorem tau_odd (p : ℕ) (hp : Odd p) :
    tau (d := 3) ![2,p,p] = 1 / Real.sqrt (2 * p - 1 : ℝ) := by
  simpa [capacity, hp] using tau_two p p hp.pos le_rfl

theorem tau_even (p : ℕ) (hp : 0 < p) (he : Even p) :
    tau ![2,p,p] = 1 / Real.sqrt (2 * p : ℝ) := by
  simpa [capacity, Nat.not_odd_iff_even.mpr he] using tau_two p p hp le_rfl

theorem tau_rect (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    tau ![2,p,q] = 1 / Real.sqrt (2 * p : ℝ) := by
  simpa [capacity, hpq.ne] using tau_two p q hp hpq.le

/-- Any positive number of binary modes followed by the ordered dimensions `p,q`. -/
theorem tau_two_prefix (k p q : ℕ) (hp : 0 < p) (hpq : p ≤ q) :
    tau (binary (binaryPrefix ![p,q] k)) =
      1 / Real.sqrt (2 ^ k * capacity p q) := by
  rw [tau_binaryPrefix _ (dims_pos hp (hp.trans_le hpq)) k]
  change tau ![2,p,q] / Real.sqrt (2 ^ k) = _
  rw [tau_two p q hp hpq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ k)]
  ring

end TensorFrontiers.TR19

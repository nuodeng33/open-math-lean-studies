module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectral Theory, Inertia, and Courant–Fischer for Hermitian Matrices

Provides the unified real-symmetric / complex-Hermitian spectral foundation over `[RCLike 𝕜]`
for `StructureCompetition/SYMMETRIC.md`:
- `HermMat 𝕜 n`: the real normed vector space of `n × n` Hermitian matrices over `𝕜`.
- `rankOne u`: the rank-≤1 Hermitian outer product `u u^*`.
- `eigDesc Y`: eigenvalues of `Y` in descending order, with orthonormal eigenbasis `eigBasis Y`.
- `posIndex Y`, `negIndex Y`: numbers of strictly positive / negative eigenvalues.
- Courant–Fischer bounds, Sylvester's law of inertia, Weyl's perturbation / interlacing inequalities,
  continuity of ordered eigenvalues, and closedness of the signature loci `sigLocus` and `rankLocus`.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.Elementwise
open Matrix

namespace StructureCompetition

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real submodule of `n × n` Hermitian matrices over `𝕜` (`ℝ` or `ℂ`). -/
def hermSubmodule (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) where
  carrier := { A | A.IsHermitian }
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r A hA := by
    change Matrix.IsHermitian (r • A)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- The real vector space of `n × n` Hermitian matrices over `𝕜` (`ℝ` or `ℂ`). -/
abbrev HermMat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := hermSubmodule 𝕜 n

namespace HermMat

variable {n : ℕ}

/-- Coercion to the underlying matrix. -/
abbrev mat (Y : HermMat 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜 := Y.1

lemma isHermitian (Y : HermMat 𝕜 n) : Y.1.IsHermitian := Y.2

@[ext]
lemma ext {X Y : HermMat 𝕜 n} (h : X.1 = Y.1) : X = Y := Subtype.ext h

@[simp] lemma coe_zero : ((0 : HermMat 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜) = 0 := rfl
@[simp] lemma coe_add (X Y : HermMat 𝕜 n) : ((X + Y : HermMat 𝕜 n) : Matrix _ _ _) = X.1 + Y.1 := rfl
@[simp] lemma coe_neg (X : HermMat 𝕜 n) : ((-X : HermMat 𝕜 n) : Matrix _ _ _) = -X.1 := rfl
@[simp] lemma coe_sub (X Y : HermMat 𝕜 n) : ((X - Y : HermMat 𝕜 n) : Matrix _ _ _) = X.1 - Y.1 := rfl
@[simp] lemma coe_smul (r : ℝ) (X : HermMat 𝕜 n) :
    ((r • X : HermMat 𝕜 n) : Matrix _ _ _) = (r : 𝕜) • X.1 := by
  ext i j
  change r • X.1 i j = (r : 𝕜) * X.1 i j
  exact RCLike.real_smul_eq_coe_mul r (X.1 i j)

@[simp] lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → HermMat 𝕜 n) :
    ((∑ i ∈ s, f i : HermMat 𝕜 n) : Matrix (Fin n) (Fin n) 𝕜) = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma mul_star_self (c : 𝕜) : c * star c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
  simpa [RCLike.star_def] using RCLike.mul_conj c

lemma isClosed_hermitian : IsClosed { A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHermitian } := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) 𝕜 => Aᴴ) :=
    continuous_matrix fun i j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  exact isClosed_eq hcont continuous_id

/-- Diagonal Hermitian matrix from a real vector. -/
def diag (d : Fin n → ℝ) : HermMat 𝕜 n :=
  ⟨Matrix.diagonal (fun i => (d i : 𝕜)), by
    change Matrix.IsHermitian (Matrix.diagonal (fun i => (d i : 𝕜)))
    rw [Matrix.isHermitian_diagonal_iff]
    intro i; exact RCLike.conj_ofReal (d i)⟩

@[simp] lemma diag_coe (d : Fin n → ℝ) :
    (diag (𝕜 := 𝕜) d).1 = Matrix.diagonal (fun i => (d i : 𝕜)) := rfl

/-- Rank-at-most-1 Hermitian outer product `u u^*`. -/
def rankOne (u : Fin n → 𝕜) : HermMat 𝕜 n :=
  ⟨Matrix.vecMulVec u (star u), by
    change Matrix.IsHermitian (Matrix.vecMulVec u (star u))
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]⟩

@[simp] lemma rankOne_apply (u : Fin n → 𝕜) (i j : Fin n) :
    (rankOne u).1 i j = u i * star (u j) := rfl

lemma rankOne_zero : rankOne (0 : Fin n → 𝕜) = 0 := by
  ext i j; simp

lemma rankOne_smul (c : 𝕜) (u : Fin n → 𝕜) :
    rankOne (c • u) = (‖c‖ ^ 2 : ℝ) • rankOne u := by
  ext i j
  simp only [rankOne_apply, Pi.smul_apply, smul_eq_mul, star_mul', coe_smul,
    Matrix.smul_apply]
  calc c * u i * (star c * star (u j))
      = (c * star c) * (u i * star (u j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : 𝕜) * (u i * star (u j)) := by rw [mul_star_self]

lemma rankOne_mulVec (u x : Fin n → 𝕜) :
    (rankOne u).1 *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

lemma trace_rankOne (u : Fin n → 𝕜) :
    Matrix.trace (rankOne u).1 = ∑ i : Fin n, ((‖u i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOne_apply]
  refine Finset.sum_congr rfl fun i _ => mul_star_self (u i)

lemma re_trace_rankOne (u : Fin n → 𝕜) :
    RCLike.re (Matrix.trace (rankOne u).1) = ∑ i : Fin n, ‖u i‖ ^ 2 := by
  rw [trace_rankOne, map_sum]
  refine Finset.sum_congr rfl fun i _ => RCLike.ofReal_re _

lemma rankOne_eq_zero_iff (u : Fin n → 𝕜) : rankOne u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have htr : RCLike.re (Matrix.trace (rankOne u).1) = 0 := by simp [h]
    rw [re_trace_rankOne] at htr
    ext i
    have hi : ‖u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp htr i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl; exact rankOne_zero

lemma continuous_rankOne : Continuous (rankOne (𝕜 := 𝕜) (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  exact (continuous_apply i).mul (continuous_star.comp (continuous_apply j))

/-- Congruence `P Y P^*` on Hermitian matrices. -/
def conjHerm (P : Matrix (Fin n) (Fin n) 𝕜) (Y : HermMat 𝕜 n) : HermMat 𝕜 n :=
  ⟨P * Y.1 * Pᴴ, by
    change (P * Y.1 * Pᴴ)ᴴ = P * Y.1 * Pᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Y.2.eq, Matrix.mul_assoc]⟩

@[simp] lemma conjHerm_coe (P : Matrix (Fin n) (Fin n) 𝕜) (Y : HermMat 𝕜 n) :
    (conjHerm P Y).1 = P * Y.1 * Pᴴ := rfl

lemma conjHerm_rankOne (P : Matrix (Fin n) (Fin n) 𝕜) (u : Fin n → 𝕜) :
    conjHerm P (rankOne u) = rankOne (P *ᵥ u) := by
  ext i j
  simp only [conjHerm_coe, rankOne_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### Descending eigenvalues and orthonormal eigenbasis -/

/-- The `k`-th eigenvalue of `Y` in descending order: `eigDesc Y 0 ≥ eigDesc Y 1 ≥ ... ≥ eigDesc Y (n-1)`. -/
noncomputable def eigDesc (Y : HermMat 𝕜 n) (k : Fin n) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) k

lemma eigDesc_antitone (Y : HermMat 𝕜 n) : Antitone (eigDesc Y) :=
  LinearMap.IsSymmetric.eigenvalues_antitone ..

/-- Orthonormal basis of eigenvectors ordered consistently with `eigDesc Y`. -/
noncomputable def eigBasis (Y : HermMat 𝕜 n) :
    OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))

lemma toEuclideanLin_eigBasis (Y : HermMat 𝕜 n) (k : Fin n) :
    Matrix.toEuclideanLin Y.1 (eigBasis Y k) = (eigDesc Y k : 𝕜) • eigBasis Y k :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).apply_eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)) k

lemma mulVec_eigBasis (Y : HermMat 𝕜 n) (k : Fin n) :
    Y.1 *ᵥ (eigBasis Y k).ofLp = (eigDesc Y k : 𝕜) • (eigBasis Y k).ofLp := by
  have h := congrArg WithLp.ofLp (toEuclideanLin_eigBasis Y k)
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h

/-- Spectral decomposition of `Y` as a sum of rank-1 eigenprojections. -/
theorem spectral_sum (Y : HermMat 𝕜 n) :
    Y = ∑ k : Fin n, eigDesc Y k • rankOne (eigBasis Y k).ofLp := by
  ext i j
  have hvec : ∀ x : EuclideanSpace 𝕜 (Fin n),
      Y.1 *ᵥ x.ofLp = (∑ k : Fin n, eigDesc Y k • rankOne (eigBasis Y k).ofLp).1 *ᵥ x.ofLp := by
    intro x
    have hx := (eigBasis Y).sum_repr x
    conv_lhs => rw [← hx]
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, mulVec_eigBasis]
    rw [coe_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_smul, Matrix.smul_mulVec, rankOne_mulVec]
    have hinner : star (eigBasis Y k).ofLp ⬝ᵥ x.ofLp = (eigBasis Y).repr x k := by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
    rw [hinner, smul_smul, smul_smul, mul_comm]
  have hcol : ∀ j, Y.1 *ᵥ Pi.single j (1 : 𝕜) =
      (∑ k : Fin n, eigDesc Y k • rankOne (eigBasis Y k).ofLp).1 *ᵥ Pi.single j (1 : 𝕜) := by
    intro j
    simpa using hvec (WithLp.toLp 2 (Pi.single j (1 : 𝕜)))
  have := congrFun (hcol j) i
  simpa [Matrix.mulVec_single] using this

/-- Real quadratic form / Rayleigh numerator `⟨x, Y x⟩ = Re(x^* Y x)`. -/
noncomputable def rayleigh (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin Y.1 x))

lemma rayleigh_eq_re_dotProduct (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh Y x = RCLike.re (star x.ofLp ⬝ᵥ (Y.1 *ᵥ x.ofLp)) := by
  simp [rayleigh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]

lemma rayleigh_add (X Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (X + Y) x = rayleigh X x + rayleigh Y x := by
  simp [rayleigh, map_add, inner_add_right]

lemma rayleigh_sub (X Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (X - Y) x = rayleigh X x - rayleigh Y x := by
  simp [rayleigh, map_sub, inner_sub_right]

lemma rayleigh_neg (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (-Y) x = -rayleigh Y x := by
  simp [rayleigh, map_neg, inner_neg_right]

lemma rayleigh_smul (r : ℝ) (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (r • Y) x = r * rayleigh Y x := by
  rw [rayleigh_eq_re_dotProduct, rayleigh_eq_re_dotProduct, coe_smul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]

lemma rayleigh_rankOne (u : Fin n → 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (rankOne u) x = ‖star u ⬝ᵥ x.ofLp‖ ^ 2 := by
  rw [rayleigh_eq_re_dotProduct, rankOne_mulVec, dotProduct_smul, smul_eq_mul]
  have hstar : star x.ofLp ⬝ᵥ u = star (star u ⬝ᵥ x.ofLp) := by
    simp [dotProduct, star_sum, star_mul', mul_comm]
  rw [hstar, mul_star_self, RCLike.ofReal_re]

lemma rayleigh_conjHerm (P : Matrix (Fin n) (Fin n) 𝕜) (Y : HermMat 𝕜 n)
    (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh (conjHerm P Y) x = rayleigh Y (WithLp.toLp 2 (Pᴴ *ᵥ x.ofLp)) := by
  rw [rayleigh_eq_re_dotProduct, rayleigh_eq_re_dotProduct]
  congr 1
  simp only [conjHerm_coe, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec]
  have hst : star x.ofLp ᵥ* P = star (Pᴴ *ᵥ x.ofLp) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      star_mul', mul_comm]
  rw [hst]

/-- Spectral expansion of the Rayleigh quadratic form. -/
lemma rayleigh_spectral (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh Y x = ∑ k : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 := by
  have hx := (eigBasis Y).sum_repr x
  have hy : Matrix.toEuclideanLin Y.1 x =
      ∑ k : Fin n, ((eigDesc Y k : 𝕜) * (eigBasis Y).repr x k) • eigBasis Y k := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toEuclideanLin_eigBasis, smul_smul, mul_comm]
  rw [rayleigh, hy, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, OrthonormalBasis.repr_apply_apply]
  have hconj : inner 𝕜 x (eigBasis Y k) = star (inner 𝕜 (eigBasis Y k) x) :=
    (inner_conj_symm _ _).symm
  rw [hconj]
  have hprod : (eigDesc Y k : 𝕜) * inner 𝕜 (eigBasis Y k) x * star (inner 𝕜 (eigBasis Y k) x) =
      ((eigDesc Y k * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [mul_assoc, mul_star_self, ← RCLike.ofReal_mul]
  rw [hprod, RCLike.ofReal_re]

lemma sum_norm_sq_eigBasis (Y : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)) :
    ∑ k : Fin n, ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (eigBasis Y).sum_sq_norm_inner_right x

/-! ### Helper for eigenvector spans and Courant–Fischer Min-Max Bounds -/

private lemma finrank_span_eigBasis (Y : HermMat 𝕜 n) (S : Finset (Fin n)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n)))) = S.card := by
  have hli : LinearIndependent 𝕜 (fun j : (S : Set (Fin n)) => eigBasis Y j.1) :=
    (eigBasis Y).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [Set.image_eq_range, finrank_span_eq_card hli]; simp

private lemma inner_eq_zero_of_mem_span_eigBasis {Y : HermMat 𝕜 n} {S : Finset (Fin n)}
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n))))
    {j : Fin n} (hj : j ∉ S) :
    inner 𝕜 (eigBasis Y j) x = 0 := by
  refine Submodule.span_induction (p := fun y _ => inner 𝕜 (eigBasis Y j) y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩
    exact (eigBasis Y).orthonormal.2 (fun h => hj (h ▸ hi))
  · simp
  · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
  · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]

/-- Upper Courant–Fischer bound: any subspace `W` of dimension `≥ k + 1` contains a unit vector
with Rayleigh quotient `≤ eigDesc Y k`. -/
theorem exists_unit_rayleigh_le (Y : HermMat 𝕜 n) (k : Fin n)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hW : k.1 + 1 ≤ Module.finrank 𝕜 W) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh Y x ≤ eigDesc Y k := by
  let S : Finset (Fin n) := Finset.Ici k
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n)))
  have hV_dim : Module.finrank 𝕜 V = n - k.1 := by
    rw [finrank_span_eigBasis, Fin.card_Ici]
  have hinter : 0 < Module.finrank 𝕜 (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
    have hsup : Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≤ n :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hne : (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hinter; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let x : EuclideanSpace 𝕜 (Fin n) := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hxW : x ∈ W := W.smul_mem ((‖v‖⁻¹ : ℝ) : 𝕜) hv_mem.1
  have hxV : x ∈ V := V.smul_mem ((‖v‖⁻¹ : ℝ) : 𝕜) hv_mem.2
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ hv_norm]
  refine ⟨x, hxW, hx_norm, ?_⟩
  rw [rayleigh_spectral]
  calc ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2
      ≤ ∑ j : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hjk : k ≤ j
        · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
        · have hjnot : j ∉ S := by simp [S, hjk]
          simp [inner_eq_zero_of_mem_span_eigBasis hxV hjnot]
    _ = eigDesc Y k * ∑ j : Fin n, ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = eigDesc Y k := by rw [sum_norm_sq_eigBasis, hx_norm, one_pow, mul_one]

/-- Lower Courant–Fischer bound: any subspace `W` of dimension `≥ n - k` contains a unit vector
with Rayleigh quotient `≥ eigDesc Y k`. -/
theorem exists_unit_rayleigh_ge (Y : HermMat 𝕜 n) (k : Fin n)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (hW : n - k.1 ≤ Module.finrank 𝕜 W) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ eigDesc Y k ≤ rayleigh Y x := by
  let S : Finset (Fin n) := Finset.Iic k
  let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (S : Set (Fin n)))
  have hV_dim : Module.finrank 𝕜 V = k.1 + 1 := by
    rw [finrank_span_eigBasis, Fin.card_Iic]
  have hinter : 0 < Module.finrank 𝕜 (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W V
    have hsup : Module.finrank 𝕜 (W ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≤ n :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  have hne : (W ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hinter; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  let x : EuclideanSpace 𝕜 (Fin n) := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hxW : x ∈ W := W.smul_mem ((‖v‖⁻¹ : ℝ) : 𝕜) hv_mem.1
  have hxV : x ∈ V := V.smul_mem ((‖v‖⁻¹ : ℝ) : 𝕜) hv_mem.2
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ hv_norm]
  refine ⟨x, hxW, hx_norm, ?_⟩
  rw [rayleigh_spectral]
  calc eigDesc Y k
      = eigDesc Y k * ∑ j : Fin n, ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
        rw [sum_norm_sq_eigBasis, hx_norm, one_pow, mul_one]
    _ = ∑ j : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hjk : j ≤ k
        · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
        · have hjnot : j ∉ S := by simp [S, hjk]
          simp [inner_eq_zero_of_mem_span_eigBasis hxV hjnot]

/-- Weyl's inequality: `eigDesc (X + Y) (i + j) ≤ eigDesc X i + eigDesc Y j`. -/
theorem weyl_add_le (X Y : HermMat 𝕜 n) {i j : Fin n} (hij : i.1 + j.1 < n) :
    eigDesc (X + Y) ⟨i.1 + j.1, hij⟩ ≤ eigDesc X i + eigDesc Y j := by
  let VX : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Submodule.span 𝕜 ((fun k => eigBasis X k) '' (Finset.Ici i : Set (Fin n)))
  let VY : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    Submodule.span 𝕜 ((fun k => eigBasis Y k) '' (Finset.Ici j : Set (Fin n)))
  have hVX : Module.finrank 𝕜 VX = n - i.1 := by rw [finrank_span_eigBasis, Fin.card_Ici]
  have hVY : Module.finrank 𝕜 VY = n - j.1 := by rw [finrank_span_eigBasis, Fin.card_Ici]
  have hW : n - (i.1 + j.1) ≤ Module.finrank 𝕜 (VX ⊓ VY : Submodule 𝕜 _) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq VX VY
    have hsup : Module.finrank 𝕜 (VX ⊔ VY : Submodule 𝕜 _) ≤ n :=
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
    omega
  obtain ⟨x, hx, hx1, hge⟩ := exists_unit_rayleigh_ge (X + Y) ⟨i.1 + j.1, hij⟩ (VX ⊓ VY) hW
  have hXle : rayleigh X x ≤ eigDesc X i := by
    rw [rayleigh_spectral]
    calc ∑ k : Fin n, eigDesc X k * ‖inner 𝕜 (eigBasis X k) x‖ ^ 2
        ≤ ∑ k : Fin n, eigDesc X i * ‖inner 𝕜 (eigBasis X k) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hki : i ≤ k
          · exact mul_le_mul_of_nonneg_right (eigDesc_antitone X hki) (sq_nonneg _)
          · simp [inner_eq_zero_of_mem_span_eigBasis hx.1 (by simp [hki] : k ∉ Finset.Ici i)]
      _ = eigDesc X i := by rw [← Finset.mul_sum, sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
  have hYle : rayleigh Y x ≤ eigDesc Y j := by
    rw [rayleigh_spectral]
    calc ∑ k : Fin n, eigDesc Y k * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2
        ≤ ∑ k : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y k) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hkj : j ≤ k
          · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hkj) (sq_nonneg _)
          · simp [inner_eq_zero_of_mem_span_eigBasis hx.2 (by simp [hkj] : k ∉ Finset.Ici j)]
      _ = eigDesc Y j := by rw [← Finset.mul_sum, sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
  rw [rayleigh_add] at hge
  linarith

/-- Eigenvalues of `-Y` are negated and reversed. -/
lemma eigDesc_neg (Y : HermMat 𝕜 n) (k : Fin n) :
    eigDesc (-Y) k = -eigDesc Y ⟨n - 1 - k.1, by omega⟩ := by
  let k' : Fin n := ⟨n - 1 - k.1, by omega⟩
  have hle : eigDesc (-Y) k ≤ -eigDesc Y k' := by
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (Finset.Iic k' : Set (Fin n)))
    have hV : Module.finrank 𝕜 V = k'.1 + 1 := by rw [finrank_span_eigBasis, Fin.card_Iic]
    have hdim : n - k.1 ≤ Module.finrank 𝕜 V := by rw [hV]; dsimp [k']; omega
    obtain ⟨x, hxV, hx1, hge⟩ := exists_unit_rayleigh_ge (-Y) k V hdim
    have hYge : eigDesc Y k' ≤ rayleigh Y x := by
      rw [rayleigh_spectral]
      calc eigDesc Y k'
          = eigDesc Y k' * ∑ j : Fin n, ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
            rw [sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
        _ = ∑ j : Fin n, eigDesc Y k' * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hjk : j ≤ k'
            · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
            · simp [inner_eq_zero_of_mem_span_eigBasis hxV (by simp [hjk] : j ∉ Finset.Iic k')]
    rw [rayleigh_neg] at hge
    linarith
  have hge : -eigDesc Y k' ≤ eigDesc (-Y) k := by
    let V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
      Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (Finset.Ici k' : Set (Fin n)))
    have hV : Module.finrank 𝕜 V = n - k'.1 := by rw [finrank_span_eigBasis, Fin.card_Ici]
    have hdim : k.1 + 1 ≤ Module.finrank 𝕜 V := by rw [hV]; dsimp [k']; omega
    obtain ⟨x, hxV, hx1, hle'⟩ := exists_unit_rayleigh_le (-Y) k V hdim
    have hYle : rayleigh Y x ≤ eigDesc Y k' := by
      rw [rayleigh_spectral]
      calc ∑ j : Fin n, eigDesc Y j * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2
          ≤ ∑ j : Fin n, eigDesc Y k' * ‖inner 𝕜 (eigBasis Y j) x‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hjk : k' ≤ j
            · exact mul_le_mul_of_nonneg_right (eigDesc_antitone Y hjk) (sq_nonneg _)
            · simp [inner_eq_zero_of_mem_span_eigBasis hxV (by simp [hjk] : j ∉ Finset.Ici k')]
        _ = eigDesc Y k' := by rw [← Finset.mul_sum, sum_norm_sq_eigBasis, hx1, one_pow, mul_one]
    rw [rayleigh_neg] at hle'
    linarith
  linarith

/-- Continuity of each ordered eigenvalue `Y ↦ eigDesc Y k`. -/
lemma continuous_eigDesc (k : Fin n) : Continuous (fun Y : HermMat 𝕜 n => eigDesc Y k) := by
  refine Metric.continuous_iff.mpr fun Y ε hε => ?_
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact k.elim0)
  have hbound : ∀ (A : HermMat 𝕜 n) (x : EuclideanSpace 𝕜 (Fin n)), ‖x‖ = 1 →
      |rayleigh A x| ≤ (n : ℝ) * ‖A‖ := by
    intro A x hx1
    rw [rayleigh_eq_re_dotProduct]
    calc |RCLike.re (star x.ofLp ⬝ᵥ (A.1 *ᵥ x.ofLp))|
        ≤ ‖star x.ofLp ⬝ᵥ (A.1 *ᵥ x.ofLp)‖ := RCLike.abs_re_le_norm _
      _ = ‖∑ i : Fin n, ∑ j : Fin n, star (x.ofLp i) * A.1 i j * x.ofLp j‖ := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖star (x.ofLp i) * A.1 i j * x.ofLp j‖ := by
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖x.ofLp i‖ * ‖A‖ * ‖x.ofLp j‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          have hAij : ‖A.1 i j‖ ≤ ‖A‖ := by
            change ‖A.1 i j‖ ≤ ‖A.1‖
            exact (norm_le_pi_norm (A.1 i) j).trans (norm_le_pi_norm A.1 i)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAij (norm_nonneg _)) (norm_nonneg _)
      _ = ‖A‖ * (∑ i : Fin n, ‖x.ofLp i‖) ^ 2 := by
          have : ∑ i : Fin n, ∑ j : Fin n, ‖x.ofLp i‖ * ‖A‖ * ‖x.ofLp j‖ =
              ‖A‖ * ((∑ i : Fin n, ‖x.ofLp i‖) * (∑ j : Fin n, ‖x.ofLp j‖)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, sq]
      _ ≤ ‖A‖ * ((n : ℝ) * ∑ i : Fin n, ‖x.ofLp i‖ ^ 2) := by
          gcongr
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
            (fun _ => (1 : ℝ)) (fun i => ‖x.ofLp i‖)
          simpa using hcs
      _ = (n : ℝ) * ‖A‖ := by
          have hxsq : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 = 1 := by
            have := EuclideanSpace.norm_sq_eq x
            rw [hx1, one_pow] at this
            simpa [Real.norm_eq_abs, sq_abs] using this.symm
          rw [hxsq, mul_one, mul_comm]
  have hspec : ∀ (A : HermMat 𝕜 n), |eigDesc A ⟨0, hn0⟩| ≤ (n : ℝ) * ‖A‖ := by
    intro A
    have h0 : eigDesc A ⟨0, hn0⟩ = rayleigh A (eigBasis A ⟨0, hn0⟩) := by
      rw [rayleigh_spectral]
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp [(eigBasis A).orthonormal.1]
      · intro j _ hne
        simp [(eigBasis A).orthonormal.2 hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0]
    exact hbound A (eigBasis A ⟨0, hn0⟩) ((eigBasis A).orthonormal.1 _)
  refine ⟨ε / ((n : ℝ) + 1), by positivity, fun Z hZ => ?_⟩
  rw [Real.dist_eq]
  have h1 : eigDesc Z k - eigDesc Y k ≤ eigDesc (Z - Y) ⟨0, hn0⟩ := by
    have := weyl_add_le Y (Z - Y) (i := k) (j := ⟨0, hn0⟩) (by simp)
    have hsum : Y + (Z - Y) = Z := by abel
    rw [hsum] at this
    simpa using sub_le_iff_le_add'.mpr this
  have h2 : eigDesc Y k - eigDesc Z k ≤ eigDesc (Y - Z) ⟨0, hn0⟩ := by
    have := weyl_add_le Z (Y - Z) (i := k) (j := ⟨0, hn0⟩) (by simp)
    have hsum : Z + (Y - Z) = Y := by abel
    rw [hsum] at this
    simpa using sub_le_iff_le_add'.mpr this
  have hZY : ‖Z - Y‖ < ε / ((n : ℝ) + 1) := by simpa [dist_eq_norm] using hZ
  have hYZ : ‖Y - Z‖ < ε / ((n : ℝ) + 1) := by rwa [norm_sub_rev]
  have h1' : eigDesc Z k - eigDesc Y k ≤ (n : ℝ) * ‖Z - Y‖ :=
    h1.trans ((le_abs_self _).trans (hspec (Z - Y)))
  have h2' : eigDesc Y k - eigDesc Z k ≤ (n : ℝ) * ‖Y - Z‖ :=
    h2.trans ((le_abs_self _).trans (hspec (Y - Z)))
  have hlt : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ε := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith
  rw [abs_lt]
  constructor
  · have : (n : ℝ) * ‖Y - Z‖ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hYZ.le (Nat.cast_nonneg n)
    linarith
  · have : (n : ℝ) * ‖Z - Y‖ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hZY.le (Nat.cast_nonneg n)
    linarith

/-! ### Inertia indices `i_+(Y)`, `i_-(Y)`, rank, and signature loci -/

/-- Number of strictly positive eigenvalues `i_+(Y)`. -/
noncomputable def posIndex (Y : HermMat 𝕜 n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k)).card

/-- Number of strictly negative eigenvalues `i_-(Y)`. -/
noncomputable def negIndex (Y : HermMat 𝕜 n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0)).card

lemma posIndex_le_n (Y : HermMat 𝕜 n) : posIndex Y ≤ n := by
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma negIndex_le_n (Y : HermMat 𝕜 n) : negIndex Y ≤ n := by
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma eigDesc_eq_eigenvalues₀ (Y : HermMat 𝕜 n) (k : Fin n) :
    eigDesc Y k = Y.2.eigenvalues₀ (k.cast (Fintype.card_fin n).symm) := by
  unfold eigDesc Matrix.IsHermitian.eigenvalues₀
  have hcast : ∀ (m₁ m₂ : ℕ) (h₁ : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = m₁)
      (h₂ : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = m₂) (hm : m₁ = m₂) (i : Fin m₁),
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).eigenvalues h₁ i =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.2).eigenvalues h₂ (i.cast hm) := by
    intro m₁ m₂ h₁ h₂ hm i
    subst hm
    rfl
  exact hcast n (Fintype.card (Fin n)) finrank_euclideanSpace_fin finrank_euclideanSpace
    (Fintype.card_fin n).symm k

lemma posIndex_add_negIndex_eq_rank (Y : HermMat 𝕜 n) :
    posIndex Y + negIndex Y = Matrix.rank Y.1 := by
  rw [Y.2.rank_eq_card_non_zero_eigs]
  have hdisj : Disjoint
      (Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k))
      (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; linarith
  rw [posIndex, negIndex, ← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun k : Fin n => 0 < eigDesc Y k)) ∪
      (Finset.univ.filter (fun k : Fin n => eigDesc Y k < 0)) =
      Finset.univ.filter (fun k : Fin n => eigDesc Y k ≠ 0) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy (eigDesc Y k) 0 with h | h | h
    · simp [h, ne_of_lt h]
    · simp [h]
    · simp [h, ne_of_gt h]
  rw [hunion, Fintype.card_subtype]
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [eigDesc_eq_eigenvalues₀] at hk
    simpa [Matrix.IsHermitian.eigenvalues, e] using hk
  · intro a _ b _ h; exact e.injective h
  · intro k hk
    refine ⟨e.symm k, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [eigDesc_eq_eigenvalues₀]
    simpa [Matrix.IsHermitian.eigenvalues, e] using hk

lemma posIndex_neg (Y : HermMat 𝕜 n) : posIndex (-Y) = negIndex Y := by
  unfold posIndex negIndex
  refine Finset.card_bij (fun k _ => (⟨n - 1 - k.1, by omega⟩ : Fin n)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [eigDesc_neg] at hk; linarith
  · intro a _ b _ h
    ext; have := congrArg Fin.val h; dsimp at this; omega
  · intro k hk
    refine ⟨⟨n - 1 - k.1, by omega⟩, ?_, by ext; dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [eigDesc_neg]
    have hidx : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin n) = k := by ext; dsimp; omega
    rw [hidx]; linarith

lemma negIndex_neg (Y : HermMat 𝕜 n) : negIndex (-Y) = posIndex Y := by
  have := posIndex_neg (-Y)
  simpa using this.symm

lemma posIndex_le_iff (Y : HermMat 𝕜 n) {p : ℕ} :
    posIndex Y ≤ p ↔ ∀ k : Fin n, p ≤ k.1 → eigDesc Y k ≤ 0 := by
  constructor
  · intro hp k hk
    by_contra hpos
    push Not at hpos
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun j : Fin n => 0 < eigDesc Y j) := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le hpos (eigDesc_antitone Y hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    change k.1 + 1 ≤ posIndex Y at hcard
    omega
  · intro hall
    have hsub : Finset.univ.filter (fun j : Fin n => 0 < eigDesc Y j) ⊆
        Finset.univ.filter (fun j : Fin n => j.1 < p) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      linarith [hall j hge]
    calc posIndex Y
        ≤ (Finset.univ.filter (fun j : Fin n => j.1 < p)).card := Finset.card_le_card hsub
      _ ≤ p := by
          have : (Finset.univ.filter (fun j : Fin n => j.1 < p)).card = min p n := by
            by_cases hpn : p ≤ n
            · rw [min_eq_left hpn]; conv_rhs => rw [← Finset.card_fin p]
              refine Finset.card_bij (fun (j : Fin n) hj => (⟨j.1, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩ : Fin p)) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro b _
                refine ⟨⟨b.1, by omega⟩, ?_, by ext; rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact b.2
            · rw [min_eq_right (le_of_not_ge hpn)]
              have : Finset.univ.filter (fun j : Fin n => j.1 < p) = Finset.univ := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
              rw [this, Finset.card_fin]
          rw [this]; exact min_le_left p n

lemma posIndex_le_iff_exists_nonpos_subspace (Y : HermMat 𝕜 n) {p : ℕ} :
    posIndex Y ≤ p ↔
      ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        n - p ≤ Module.finrank 𝕜 W ∧ ∀ x ∈ W, rayleigh Y x ≤ 0 := by
  constructor
  · intro hp
    by_cases hpn : p < n
    · let k : Fin n := ⟨p, hpn⟩
      let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.span 𝕜 ((fun j => eigBasis Y j) '' (Finset.Ici k : Set (Fin n)))
      have hW : Module.finrank 𝕜 W = n - p := by rw [finrank_span_eigBasis, Fin.card_Ici]
      refine ⟨W, hW.ge, fun x hx => ?_⟩
      rw [rayleigh_spectral]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hjk : k ≤ j
      · exact mul_nonpos_of_nonpos_of_nonneg ((posIndex_le_iff Y).mp hp j hjk) (sq_nonneg _)
      · simp [inner_eq_zero_of_mem_span_eigBasis hx (by simp [hjk] : j ∉ Finset.Ici k)]
    · refine ⟨⊥, by omega, fun x hx => ?_⟩
      have hx0 : x = 0 := by simpa using hx
      simp [hx0, rayleigh]
  · rintro ⟨W, hW, hnonpos⟩
    rw [posIndex_le_iff]
    intro k hk
    have hW' : n - k.1 ≤ Module.finrank 𝕜 W := le_trans (Nat.sub_le_sub_left hk n) hW
    obtain ⟨x, hxW, _, hge⟩ := exists_unit_rayleigh_ge Y k W hW'
    exact hge.trans (hnonpos x hxW)

/-- Sylvester's law of inertia: congruence by an invertible matrix preserves `posIndex` and `negIndex`. -/
theorem posIndex_conjHerm_of_isUnit {P : Matrix (Fin n) (Fin n) 𝕜} (hP : IsUnit P)
    (Y : HermMat 𝕜 n) : posIndex (conjHerm P Y) = posIndex Y := by
  have hle : ∀ (Q : Matrix (Fin n) (Fin n) 𝕜), IsUnit Q → ∀ Z : HermMat 𝕜 n,
      posIndex (conjHerm Q Z) ≤ posIndex Z := by
    intro Q hQ Z
    rw [posIndex_le_iff_exists_nonpos_subspace]
    obtain ⟨W, hW, hnonpos⟩ := (posIndex_le_iff_exists_nonpos_subspace Z).mp le_rfl
    have hQstar : IsUnit Qᴴ := by
      rcases hQ with ⟨u, rfl⟩
      exact ⟨⟨u.1ᴴ, u.2ᴴ, by rw [← Matrix.conjTranspose_mul, u.4, Matrix.conjTranspose_one],
        by rw [← Matrix.conjTranspose_mul, u.3, Matrix.conjTranspose_one]⟩, rfl⟩
    let L : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
      LinearEquiv.ofBijective (Matrix.toEuclideanLin Qᴴ)
        (by
          have hinj : Function.Injective (Matrix.toEuclideanLin Qᴴ) := by
            intro x y hxy
            rcases hQstar with ⟨u, hu⟩
            have h1 : Qᴴ *ᵥ x.ofLp = Qᴴ *ᵥ y.ofLp := congrArg WithLp.ofLp hxy
            have h2 := congrArg (u.2 *ᵥ ·) h1
            simp only [Matrix.mulVec_mulVec, ← hu, u.4, Matrix.one_mulVec] at h2
            exact WithLp.ofLp_injective 2 h2
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
    refine ⟨W.comap L.toLinearMap, ?_, fun x hx => ?_⟩
    · have hdim : Module.finrank 𝕜 (W.comap L.toLinearMap) = Module.finrank 𝕜 W := by
        have heq : W.comap L.toLinearMap = W.map L.symm.toLinearMap := by
          ext x
          exact ⟨fun h => ⟨L x, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [heq, LinearEquiv.finrank_map_eq]
      omega
    · rw [rayleigh_conjHerm]
      exact hnonpos (L x) hx
  apply le_antisymm (hle P hP Y)
  rcases hP with ⟨u, rfl⟩
  have hinv : conjHerm u.2 (conjHerm u.1 Y) = Y := by
    apply ext
    have h1 : u.2 * (u.1 * Y.1 * u.1ᴴ) * u.2ᴴ = (u.2 * u.1) * Y.1 * (u.2 * u.1)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [conjHerm_coe, conjHerm_coe, h1, u.4, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have := hle u.2 ⟨u⁻¹, rfl⟩ (conjHerm u.1 Y)
  rwa [hinv] at this

theorem negIndex_conjHerm_of_isUnit {P : Matrix (Fin n) (Fin n) 𝕜} (hP : IsUnit P)
    (Y : HermMat 𝕜 n) : negIndex (conjHerm P Y) = negIndex Y := by
  rw [← posIndex_neg, ← posIndex_neg]
  have hneg : -conjHerm P Y = conjHerm P (-Y) := by
    apply ext; simp [conjHerm_coe]
  rw [hneg]
  exact posIndex_conjHerm_of_isUnit hP (-Y)

/-- Weyl interlacing for `B_p`: if `posIndex Z ≤ p` and `i + p < n`,
then `eigDesc (Y - Z) i ≥ eigDesc Y (i + p)`. -/
theorem weyl_sub_of_posIndex_le {Y Z : HermMat 𝕜 n} {p : ℕ} (hZ : posIndex Z ≤ p)
    {i : ℕ} (hip : i + p < n) :
    eigDesc Y ⟨i + p, hip⟩ ≤ eigDesc (Y - Z) ⟨i, by omega⟩ := by
  have h := weyl_add_le (Y - Z) Z (i := ⟨i, by omega⟩) (j := ⟨p, by omega⟩) hip
  have hsum : (Y - Z) + Z = Y := by abel
  rw [hsum] at h
  have hZp : eigDesc Z ⟨p, by omega⟩ ≤ 0 := (posIndex_le_iff Z).mp hZ ⟨p, by omega⟩ le_rfl
  linarith

/-- The closed signature locus `B_p = { Y | i_+(Y) ≤ p ∧ i_-(Y) ≤ m - p }`. -/
def sigLocus (𝕜 : Type*) [RCLike 𝕜] (n m p : ℕ) : Set (HermMat 𝕜 n) :=
  { Y | posIndex Y ≤ p ∧ negIndex Y ≤ m - p }

/-- The rank-at-most-`m` locus `L_m = { Y | rank(Y) ≤ m }`. -/
def rankLocus (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) : Set (HermMat 𝕜 n) :=
  { Y | Matrix.rank Y.1 ≤ m }

lemma isClosed_posIndex_le (p : ℕ) : IsClosed { Y : HermMat 𝕜 n | posIndex Y ≤ p } := by
  have : { Y : HermMat 𝕜 n | posIndex Y ≤ p } =
      ⋂ (k : Fin n) (_ : p ≤ k.1), { Y : HermMat 𝕜 n | eigDesc Y k ≤ 0 } := by
    ext Y; simp [posIndex_le_iff]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (continuous_eigDesc k) continuous_const

lemma isClosed_negIndex_le (q : ℕ) : IsClosed { Y : HermMat 𝕜 n | negIndex Y ≤ q } := by
  have : { Y : HermMat 𝕜 n | negIndex Y ≤ q } =
      (fun Y : HermMat 𝕜 n => -Y) ⁻¹' { Y : HermMat 𝕜 n | posIndex Y ≤ q } := by
    ext Y; simp [posIndex_neg]
  rw [this]
  exact (isClosed_posIndex_le q).preimage continuous_neg

lemma isClosed_sigLocus (m p : ℕ) : IsClosed (sigLocus 𝕜 n m p) :=
  (isClosed_posIndex_le p).inter (isClosed_negIndex_le (m - p))

lemma isClosed_rankLocus (m : ℕ) : IsClosed (rankLocus 𝕜 n m) := by
  have : rankLocus 𝕜 n m = ⋃ p ∈ Finset.range (m + 1), sigLocus 𝕜 n m p := by
    ext Y
    simp only [rankLocus, sigLocus, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      ← posIndex_add_negIndex_eq_rank]
    constructor
    · intro h; exact ⟨posIndex Y, by omega, le_rfl, by omega⟩
    · rintro ⟨p, hp, h1, h2⟩; omega
  rw [this]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun p _ => isClosed_sigLocus m p

lemma isOpen_posIndex_ge (p : ℕ) : IsOpen { Y : HermMat 𝕜 n | p ≤ posIndex Y } := by
  by_cases hp : p = 0
  · subst hp; simp
  · have : { Y : HermMat 𝕜 n | p ≤ posIndex Y } = ({ Y : HermMat 𝕜 n | posIndex Y ≤ p - 1 })ᶜ := by
      ext Y; simp; omega
    rw [this]
    exact (isClosed_posIndex_le (p - 1)).isOpen_compl

lemma isOpen_negIndex_ge (q : ℕ) : IsOpen { Y : HermMat 𝕜 n | q ≤ negIndex Y } := by
  by_cases hq : q = 0
  · subst hq; simp
  · have : { Y : HermMat 𝕜 n | q ≤ negIndex Y } = ({ Y : HermMat 𝕜 n | negIndex Y ≤ q - 1 })ᶜ := by
      ext Y; simp; omega
    rw [this]
    exact (isClosed_negIndex_le (q - 1)).isOpen_compl

end HermMat

end StructureCompetition

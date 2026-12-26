module

public import TensorFrontiers.TR19.Reduction.Unary
public import TensorFrontiers.TR19.Rigidity.Frames
public import StructureCompetition.BinaryMode.SingularFrame

/-! Contracting the first argument preserves a spectral bound. A deficient
direction transfers its full energy deficit to the Frobenius bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition.BinaryMode (Vec basis_at finrank_vec orthogonal_image_basis)
open scoped Matrix RealInnerProductSpace

namespace TensorFrontiers.TR19.FourMixed

open Extension Reduction Pencil

variable {a d : ℕ} (n : Fin d → ℕ)

/-- Contraction along the leading mode. -/
def peel (T : Tensor (prepend a n)) (x : V a) : Tensor n :=
  fun j => x ⬝ᵥ fiber a n T j

theorem peel_ball (ha : 0 < a) (hn : ∀ i, 0 < n i) {T : Tensor (prepend a n)}
    (hT : spectral (prepend a n) T ≤ 1) {x : V a} (hx : vecSq x = 1) :
    spectral n (peel n T x) ≤ 1 := by
  obtain ⟨u,hu,he⟩ := spectral_attained n hn (peel n T x)
  have h := abs_contract_le_spectral _ (prepend_pos ha hn) T _ ((unit_args a n x u).mpr ⟨hx,hu⟩)
  rw [contract_fiber] at h
  rw [← he]
  exact h.trans hT

theorem peel_frame (T : Tensor (prepend a n)) (b : OrthonormalBasis (Fin a) ℝ (Vec a)) :
    frobSq (prepend a n) T = ∑ i, frobSq n (peel n T (b i).ofLp) := by
  have he (i : Fin a) (j : Index n) :
      peel n T (b i).ofLp j =
        ⟪(WithLp.toLp 2 (fiber a n T j) : Vec a), b i⟫ := by
    simp [peel,EuclideanSpace.inner_eq_star_dotProduct]
  rw [frobSq_fiber]
  simp only [frobSq, he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [b.sum_sq_inner_left, ← Rigidity.sq_vec]

theorem one_defect (ha : 0 < a) (hn : ∀ i, 0 < n i) {T : Tensor (prepend a n)}
    (hT : spectral (prepend a n) T ≤ 1) {C : ℝ}
    (hcap : ∀ S : Tensor n, spectral n S ≤ 1 → frobSq n S ≤ C)
    {u : V a} (hu : vecSq u = 1) (hlow : frobSq n (peel n T u) ≤ C - 1) :
    frobSq (prepend a n) T ≤ a * C - 1 := by
  let x : Vec a := WithLp.toLp 2 u
  have hx : ‖x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow,← Rigidity.sq_vec]
    exact hu
  let j : Fin a := ⟨0,ha⟩
  obtain ⟨b,hb⟩ := basis_at (finrank_vec a) j hx
  rw [peel_frame n T b]
  calc
    _ ≤ ∑ i : Fin a, (C - if i = j then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = j
      · rw [hi,hb,ite_eq_left rfl]
        exact hlow
      rw [ite_eq_right hi,sub_zero]
      exact hcap _ (peel_ball n ha hn hT (by rw [Rigidity.sq_vec,b.orthonormal.1,one_pow]))
    _ = _ := by simp [Finset.sum_sub_distrib]

def sliceMap (T : Tensor (prepend a n)) : Vec a →ₗ[ℝ] EuclideanSpace ℝ (Index n) where
  toFun x := WithLp.toLp 2 (peel n T x.ofLp)
  map_add' := by
    intro x y
    ext j
    change (x.ofLp + y.ofLp) ⬝ᵥ fiber a n T j = _
    rw [add_dotProduct]
    rfl
  map_smul' := by
    intro r x
    ext j
    change (r • x.ofLp) ⬝ᵥ fiber a n T j = _
    rw [smul_dotProduct]
    rfl

theorem sliceMap_sq (T : Tensor (prepend a n)) (x : Vec a) :
    ‖sliceMap n T x‖ ^ 2 = frobSq n (peel n T x.ofLp) := by
  simp [sliceMap, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, frobSq]

/-- In a singular frame any two slices above the reduced bound span a
plane entirely above that bound. Thus at most one slice can escape it. -/
theorem plane_defect (ha : 0 < a) (hn : ∀ i, 0 < n i) {T : Tensor (prepend a n)}
    (hT : spectral (prepend a n) T ≤ 1) {C : ℝ}
    (hcap : ∀ S : Tensor n, spectral n S ≤ 1 → frobSq n S ≤ C)
    (hlow : ∀ u v : Vec a, ‖u‖ = 1 → ‖v‖ = 1 → ⟪u,v⟫ = 0 →
      ∃ x : V 2, vecSq x = 1 ∧
        frobSq n (peel n T (x 0 • u + x 1 • v).ofLp) ≤ C - 1) :
    frobSq (prepend a n) T ≤ a * (C - 1) + 1 := by
  obtain ⟨b,hb⟩ := orthogonal_image_basis (sliceMap n T).toContinuousLinearMap (finrank_vec a)
  let e (i : Fin a) := frobSq n (peel n T (b i).ofLp)
  obtain ⟨j,_,htop⟩ := Finset.exists_max_image Finset.univ e
    ⟨⟨0,ha⟩,Finset.mem_univ _⟩
  have small (i : Fin a) (hij : i ≠ j) : e i ≤ C - 1 := by
    obtain ⟨x,hx,he⟩ := hlow (b i) (b j) (b.orthonormal.1 i) (b.orthonormal.1 j)
      (b.orthonormal.2 hij)
    have hz : ⟪sliceMap n T (b i),sliceMap n T (b j)⟫ = 0 := hb i j hij
    rw [← sliceMap_sq,map_add,map_smul,map_smul,norm_add_sq_real,real_inner_smul_left,
      real_inner_smul_right,hz,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs,sliceMap_sq,sliceMap_sq] at he
    rw [vecSq, Fin.sum_univ_two] at hx
    calc
      e i = (x 0 ^ 2 + x 1 ^ 2) * e i := by rw [hx,one_mul]
      _ ≤ x 0 ^ 2 * e i + x 1 ^ 2 * e j := by
        rw [add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (htop i (Finset.mem_univ _))
          (sq_nonneg _)) _
      _ ≤ _ := by simpa only [mul_zero,add_zero] using he
  rw [peel_frame n T b]
  calc
    _ ≤ ∑ i : Fin a, (C - 1 + if i = j then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = j
      · rw [ite_eq_left hi,sub_add_cancel]
        exact hcap _ (peel_ball n ha hn hT (by rw [Rigidity.sq_vec,b.orthonormal.1,one_pow]))
      rw [ite_eq_right hi,add_zero]
      exact small i hi
    _ = _ := by simp [Finset.sum_add_distrib,mul_sub]

end TensorFrontiers.TR19.FourMixed

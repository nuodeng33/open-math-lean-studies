module

public import TensorFrontiers.TR19.Extension.Slices
public import TensorFrontiers.TR19.Hurwitz.Existence

/-!
# Extending a tensor along one axis by an orthogonal multiplication

Given slices `A i` of the multiplication, replace each fiber `z` by the
array of rows `z ᵥ* (A i)ᵀ`. The first two inputs then act as a single
unit vector. Each new slice preserves the original Frobenius norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {d a k : ℕ} (n : Fin d → ℕ)

namespace Extension

/-- Apply the transpose of each basis matrix to every fiber of the first mode. -/
def lift (A : Family a k) (T : Tensor (prepend k n)) :
    Tensor (prepend a (prepend k n)) :=
  stack a (prepend k n)
    (fun i => stack k n (fun j b => (fiber k n T b ᵥ* (A i)ᵀ) j))

private theorem fiber_lift (A : Family a k) (T : Tensor (prepend k n)) (i : Fin a)
    (b : Index n) :
    fiber k n (slice a (prepend k n) (lift n A T) i) b = fiber k n T b ᵥ* (A i)ᵀ := by
  ext j
  unfold lift
  rw [slice_stack]
  exact congrFun (slice_stack k n (fun l c => (fiber k n T c ᵥ* (A i)ᵀ) l) j) b

theorem contract_lift (A : Family a k) (T : Tensor (prepend k n))
    (u : Fin a → ℝ) (v : Fin k → ℝ) (x : Inputs n) :
    contract (prepend a (prepend k n)) (lift n A T) (args a _ (u,args k n (v,x))) =
      contract (prepend k n) T (args k n (v ᵥ* combine A u,x)) := by
  rw [contract_slice]
  simp_rw [contract_fiber, fiber_lift, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
  unfold combine
  rw [Matrix.vecMul_sum]
  simp only [Matrix.vecMul_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

variable (A : Family a k) (hA : ∀ u v, vecSq (v ᵥ* combine A u) = vecSq u * vecSq v)

include hA

private theorem slice_gram (i : Fin a) :
    (A i)ᵀ * ((A i)ᵀ)ᵀ = (1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hg := gram_of_norm (hA (Pi.single i 1))
  rw [combine_basis, sq_single] at hg
  rw [Matrix.transpose_transpose]
  exact gram_flip hg

theorem frobSq_lift (T : Tensor (prepend k n)) :
    frobSq (prepend a (prepend k n)) (lift n A T) = a * frobSq (prepend k n) T := by
  have hf (i : Fin a) : frobSq (prepend k n) (slice a _ (lift n A T) i) =
      frobSq (prepend k n) T := by
    rw [frobSq_fiber, frobSq_fiber]
    apply Finset.sum_congr rfl
    intro b _
    rw [fiber_lift, norm_of_gram (slice_gram A hA i), one_mul]
  rw [frobSq_slice]
  simp_rw [hf]
  simp

theorem spectral_lift_le (ha : 0 < a) (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (T : Tensor (prepend k n)) :
    spectral (prepend a (prepend k n)) (lift n A T) ≤ spectral (prepend k n) T := by
  have hkn := prepend_pos hk hn
  obtain ⟨y,hy,heq⟩ := spectral_attained _ (prepend_pos ha hkn) (lift n A T)
  obtain ⟨⟨u,z⟩,rfl⟩ := (args a (prepend k n)).surjective y
  obtain ⟨⟨v,x⟩,rfl⟩ := (args k n).surjective z
  obtain ⟨hu,hz⟩ := (unit_args _ _ _ _).mp hy
  obtain ⟨hv,hx⟩ := (unit_args _ _ _ _).mp hz
  rw [← heq, contract_lift]
  exact abs_contract_le_spectral _ hkn T _ ((unit_args k n _ _).mpr
    ⟨by rw [hA, hu, hv, one_mul], hx⟩)

/-- The lifted tensor retains the exact spectral norm. -/
theorem spectral_lift (ha : 0 < a) (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (T : Tensor (prepend k n)) :
    spectral (prepend a (prepend k n)) (lift n A T) = spectral (prepend k n) T := by
  refine le_antisymm (spectral_lift_le n A hA ha hk hn T) ?_
  have hkn := prepend_pos hk hn
  obtain ⟨z,hz,heq⟩ := spectral_attained _ hkn T
  obtain ⟨⟨w,x⟩,rfl⟩ := (args k n).surjective z
  obtain ⟨hw,hx⟩ := (unit_args _ _ _ _).mp hz
  let i : Fin a := ⟨0,ha⟩
  let v := w ᵥ* (A i)ᵀ
  have hv : vecSq v = 1 := by rw [show v = w ᵥ* (A i)ᵀ from rfl,
    norm_of_gram (slice_gram A hA i), hw, one_mul]
  have hu := (unit_args a (prepend k n) _ _).mpr
    ⟨sq_single i, (unit_args k n v x).mpr ⟨hv,hx⟩⟩
  have h := abs_contract_le_spectral _ (prepend_pos ha hkn) (lift n A T) _ hu
  have hg := slice_gram A hA i
  rw [Matrix.transpose_transpose, one_smul] at hg
  rw [contract_lift, combine_basis, show v = w ᵥ* (A i)ᵀ from rfl,
    Matrix.vecMul_vecMul, hg, Matrix.vecMul_one, heq] at h
  exact h

end Extension

/-- Prepending a mode of size `a` divides the ratio by `√a` whenever an orthogonal
multiplication of type `[a,k,k]` acts on the next mode. The tail is arbitrary. -/
theorem tau_extension (a k : ℕ) (ha : 0 < a) (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (h : OrthMul a k) :
    tau (prepend a (prepend k n)) = tau (prepend k n) / Real.sqrt a := by
  have hkn := prepend_pos hk hn
  refine le_antisymm ?_ (tau_prepend_lower _ _ ha hkn)
  obtain ⟨A,hA⟩ := h
  obtain ⟨T,hT,heq⟩ := tau_attained _ hkn
  have hm := (tau_isGreatest _ (prepend_pos ha hkn)).1 (Extension.lift n A T)
  rw [Extension.frobSq_lift n A hA, hT, mul_one] at hm
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt a)).mpr
    (hm.trans ((Extension.spectral_lift_le n A hA ha hk hn T).trans_eq heq))

theorem tau_extension_of_le_rho (a k : ℕ) (ha : 0 < a) (hk : 0 < k) (hn : ∀ i, 0 < n i)
    (h : a ≤ rho k) :
    tau (prepend a (prepend k n)) = tau (prepend k n) / Real.sqrt a :=
  tau_extension n a k ha hk hn (orthMul_of_le_rho a k hk h)

end TensorFrontiers.TR19

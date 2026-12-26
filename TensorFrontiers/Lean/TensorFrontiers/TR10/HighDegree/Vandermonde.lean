module

public import TensorFrontiers.TR10.HighDegree.Strict
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Binary moment lists have d-power approximations by Vandermonde interpolation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem roots (hd : 0 < d) (c : ℂ) (hc : c ≠ 0) :
    ∃ z : Space d, Function.Injective z ∧ ∀ i, (z i)^d = c := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  let η := Complex.exp (2 * Real.pi * Complex.I / d)
  have hη : IsPrimitiveRoot η d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hn : w ≠ 0 := by
    intro e
    rw [e, zero_pow hd.ne'] at hw
    exact hc hw.symm
  refine ⟨fun i => w * η^i.val, ?_, ?_⟩
  · intro i j he
    exact Fin.ext (hη.pow_inj i.isLt j.isLt (mul_left_cancel₀ hn he))
  intro i
  rw [mul_pow, hw, ← pow_mul, Nat.mul_comm, pow_mul, hη.pow_eq_one, one_pow, mul_one]

theorem interpolate (hd : 0 < d) (m : ℕ → ℂ) (h₀ : m 0 ≠ 0) (hd' : m d ≠ 0) :
    ∃ a z : Space d, ∀ i ≤ d, ∑ j, a j * (z j)^i = m i := by
  obtain ⟨z, hz, he⟩ := roots hd (m d / m 0) (div_ne_zero hd' h₀)
  have hinv : Function.Surjective ((vandermonde z)ᵀ.mulVec) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    apply regular
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  obtain ⟨a, ha⟩ := hinv (fun i => m i.val)
  have hl (i : Fin d) : ∑ j, a j * (z j)^i.val = m i.val := by
    have ho := congrFun ha i
    change (∑ j, (vandermonde z) j i * a j) = m i.val at ho
    simpa only [Matrix.vandermonde_apply, mul_comm] using ho
  refine ⟨a, z, fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl | hi'
  · have hsum : ∑ j, a j = m 0 := by simpa using hl ⟨0, hd⟩
    simp only [he, ← Finset.sum_mul, hsum]
    rw [mul_comm, div_mul_cancel₀ _ h₀]
  exact hl ⟨i, hi'⟩

def bterm (f g : Space n) (w : Word d n) (I : Finset (Fin d)) : ℂ :=
  (∏ i ∈ I, g (w i)) * ∏ i ∈ univ \ I, f (w i)

def binaryTensor (d : ℕ) (f g : Space n) (m : ℕ → ℂ) : Tensor d n :=
  fun w => ∑ I ∈ (univ : Finset (Fin d)).powerset, m I.card * bterm f g w I

theorem binary_exact (hd : 0 < d) (m : ℕ → ℂ) (h₀ : m 0 ≠ 0) (hd' : m d ≠ 0)
    (f g : Space n) :
    ∃ P : Powers n d, powers d P = binaryTensor d f g m := by
  obtain ⟨a, z, hz⟩ := interpolate hd m h₀ hd'
  refine ⟨(a, fun j x => z j * g x + f x), ?_⟩
  funext w
  simp only [powers, Finset.prod_add, Finset.mul_sum, binaryTensor]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hi : I.card ≤ d := by simpa using Finset.card_le_univ I
  rw [← hz _ hi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, bterm]
  simp only [mul_assoc]

theorem binary_limit (hd : 0 < d) (m : ℕ → ℂ) (f g : Space n) :
    SymBorder (binaryTensor d f g m) d := by
  let X (z : ℂ) := binaryTensor d f g (fun k => m k + z)
  have hc : Continuous X := by
    unfold X binaryTensor
    fun_prop
  have ht : Tendsto X (𝓝[≠] (0 : ℂ)) (𝓝 (binaryTensor d f g m)) := by
    have he : X 0 = binaryTensor d f g m := by simp [X]
    rw [← he]
    exact (hc.continuousWithinAt (s := {0}ᶜ)).tendsto
  have hn (k : ℕ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), m k + z ≠ 0 := by
    filter_upwards [punctured (Set.finite_singleton (-m k)) 0] with z hz
    exact fun he => hz (eq_neg_of_add_eq_zero_left ((add_comm z _).trans he))
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [hn 0, hn d] with z h₀ h₁
  exact subset_closure (binary_exact hd (fun k => m k + z) h₀ h₁ f g)

end TensorFrontiers.TR10.HighDegree

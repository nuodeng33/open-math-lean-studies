module

public import RA18.Model
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

/-! A finite-dimensional strict alternative for tests on labelled rows.
Separation of a subspace and the convex hull of coordinate vectors
supplies strictly positive prices on the whole test family. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem positive_price (M : Matrix κ ι ℝ)
    (h : ∀ v : ι → ℝ, (∀ i, 0 ≤ (M *ᵥ v) i) → M *ᵥ v = 0) :
    ∃ p : κ → ℝ, (∀ i, 0 < p i) ∧ ∀ j, ∑ i, p i * M i j = 0 := by
  classical
  let E : κ → (κ → ℝ) := fun i => Pi.single i 1
  let S : Set (κ → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  have hs : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hx.2,hy.2,mul_one,hab]
  have hsub : convexHull ℝ (Set.range E) ⊆ S := by
    refine convexHull_min ?_ hs
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => ?_,?_⟩
    · by_cases he : j=i <;> simp [E,he]
    simp [E]
  let R := M.mulVecLin.range
  have hd : Disjoint (R : Set (κ → ℝ)) (convexHull ℝ (Set.range E)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v,rfl⟩ hv
    obtain ⟨hu,ht⟩ := hsub hv
    simp only [mulVecLin_apply,h v hu,Pi.zero_apply,sum_const_zero,zero_ne_one] at ht
  obtain ⟨f,u,b,hf,hb,hg⟩ := geometric_hahn_banach_closed_compact R.convex
    R.isClosed_of_finiteDimensional (convex_convexHull ℝ _)
    ((Set.finite_range E).isCompact_convexHull ℝ) hd
  have hp : 0 < u := by simpa using hf 0 (Submodule.zero_mem R)
  have hz (x) (hx : x ∈ R) : f x = 0 := by
    by_contra he
    have hh := hf _ (R.smul_mem (u/f x) hx)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ he] at hh
    exact hh.false
  refine ⟨fun i => f (E i),fun i =>
    (hp.trans hb).trans (hg _ (subset_convexHull ℝ _ (Set.mem_range_self i))),?_⟩
  intro j
  let x := fun i => M i j
  have hx : x ∈ R := by
    refine ⟨Pi.single j 1,?_⟩
    rw [mulVecLin_apply,mulVec_single_one]
    rfl
  have he := hz x hx
  conv_lhs at he => rw [pi_eq_sum_univ' x,map_sum]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]


theorem price_sum (M : Matrix κ ι ℝ)
    (h : ∀ v : ι → ℝ, ∑ i, v i ≤ 0 → (∀ i, 0 ≤ (M *ᵥ v) i) →
      ∑ i, v i = 0 ∧ ∀ i, (M *ᵥ v) i = 0) :
    ∃ p : κ → ℝ, (∀ i, 0 < p i) ∧ ∀ j, ∑ i, p i * M i j = 1 := by
  let N : Matrix (Option κ) ι ℝ := Matrix.of fun o i => o.elim (-1) (fun j => M j i)
  have hn (v : ι → ℝ) : (N *ᵥ v) none = -∑ i, v i := by
    simp [N,mulVec,dotProduct]
  have hh (v) (hv : ∀ i, 0 ≤ (N *ᵥ v) i) : N *ᵥ v = 0 := by
    have ht := hv none
    rw [hn,neg_nonneg] at ht
    obtain ⟨ha,hb⟩ := h v ht (fun i => hv (some i))
    funext i
    cases i with
    | none => rw [hn,ha,neg_zero];rfl
    | some i => exact hb i
  obtain ⟨q,hq,he⟩ := positive_price N hh
  refine ⟨fun i => (q none)⁻¹*q (some i),fun i =>
    mul_pos (inv_pos.mpr (hq _)) (hq _),?_⟩
  intro j
  have hu := he j
  rw [Fintype.sum_option] at hu
  change q none * (-1) + (∑ i, q (some i) * M i j) = 0 at hu
  simp_rw [mul_assoc,← mul_sum]
  rw [show ∑ i, q (some i) * M i j = q none by linarith,inv_mul_cancel₀ (hq none).ne']

end RA18.Weight

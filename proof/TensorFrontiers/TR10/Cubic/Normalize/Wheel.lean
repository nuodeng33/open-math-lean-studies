module

public import TensorFrontiers.TR10.Cubic.Normalize.Panels
import Mathlib.Tactic.LinearCombination

/-! The cyclic edge-link identity from tetrahedral supports and face cancellation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ} {c : κ → ℂ}
    {i j : α}

def edge (p : κ → α → ℂ) (i j : α) : Finset κ :=
  univ.filter fun t => p t i ≠ 0 ∧ p t j ≠ 0

/-- One cyclic ordering around an edge. Vertex labels L and R are the
opposite endpoints in the edge link of each incident tetrahedron. -/
structure Wheel (p : κ → α → ℂ) (i j : α) where
  distinct : i ≠ j
  first : ↥(edge p i j)
  prev : Equiv.Perm ↥(edge p i j)
  L : ↥(edge p i j) → α
  R : ↥(edge p i j) → α
  ends : ∀ t, L t ≠ R t
  other : ∀ t : ↥(edge p i j), supp (p t) \ {i,j} = {L t, R t}
  panel : ∀ t : ↥(edge p i j), Panel p t (prev t)
  different : ∀ t : ↥(edge p i j), t.val ≠ (prev t).val
  next : ∀ t, R (prev t) = L t
  only : ∀ (t : ↥(edge p i j)) (f : κ), f ≠ t.val → f ≠ (prev t).val →
    p f i * p f j * p f (L t) = 0
  cycle : ∀ t, ∃ m : ℕ, (prev^[m]) first = t

omit [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem in_edge (t : ↥(edge p i j)) : p t i ≠ 0 ∧ p t j ≠ 0 :=
  (mem_filter.mp t.property).2

def density (p : κ → α → ℂ) (c : κ → ℂ) (i j : α) (t : κ) : ℂ :=
  c t * p t i * p t j

namespace Wheel

variable (W : Wheel p i j)

omit [DecidableEq κ] in
theorem left_info (t : ↥(edge p i j)) :
    W.L t ∈ supp (p t) ∧ W.L t ≠ i ∧ W.L t ≠ j := by
  have he : W.L t ∈ supp (p t) \ ({i,j} : Finset α) := by rw [W.other]; simp
  simpa only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using he

omit [DecidableEq κ] in
theorem right_mem (t : ↥(edge p i j)) : W.R t ∈ supp (p t) := by
  have he : W.R t ∈ supp (p t) \ ({i,j} : Finset α) := by rw [W.other]; simp
  exact (mem_sdiff.mp he).1

omit [DecidableEq κ] in
theorem shared (t : ↥(edge p i j)) :
    W.L t ∈ supp (p t) ∩ supp (p (W.prev t)) := by
  refine mem_inter.mpr ⟨(W.left_info t).1, ?_⟩
  rw [← W.next]
  exact W.right_mem _

theorem balance (he : cubes c p = 0) (t : ↥(edge p i j)) :
    density p c i j t * p t (W.L t) +
    density p c i j (W.prev t) * p (W.prev t) (W.L t) = 0 := by
  have hsum : (∑ f, c f * (p f i * p f j * p f (W.L t))) = 0 := by
    have hh : cubes c p i j (W.L t) = 0 := by rw [he]; rfl
    simpa only [cubes, tri, mul_assoc] using hh
  rw [← Finset.add_sum_erase _ _ (mem_univ t.val),
    ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨(W.different t).symm,
      mem_univ (W.prev t).val⟩)] at hsum
  have hz : (∑ f ∈ (univ.erase t.val).erase (W.prev t).val,
      c f * (p f i * p f j * p f (W.L t))) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [W.only _ _ (mem_erase.mp (mem_erase.mp hf).2).1 (mem_erase.mp hf).1, mul_zero]
  rw [hz, add_zero] at hsum
  simpa only [density, mul_assoc] using hsum

omit [DecidableEq κ] in
theorem two_term (t : ↥(edge p i j)) (v : α → ℂ) (hi : v i = 0) (hj : v j = 0) :
    p t ⬝ᵥ v = p t (W.L t) * v (W.L t) + p t (W.R t) * v (W.R t) := by
  have he : p t ⬝ᵥ v = ∑ a ∈ ({W.L t, W.R t} : Finset α), p t a * v a := by
    symm
    rw [← W.other]
    apply Finset.sum_subset (subset_univ _)
    intro a _ hn
    by_cases h : p t a = 0
    · rw [h, zero_mul]
    have hmem : a ∈ ({i,j} : Finset α) := by
      by_contra hne
      exact hn (mem_sdiff.mpr ⟨in_supp.mpr h,hne⟩)
    rcases mem_insert.mp hmem with e|e
    · simp [e, hi]
    simp [Finset.mem_singleton.mp e, hj]
  rw [he, sum_pair (W.ends t)]

def extract (W : Wheel p i j) (c : κ → ℂ) (t : ↥(edge p i j)) (v : α → ℂ) :=
  density p c i j t * p t (W.L t) * v (W.L t)

theorem constant (he : cubes c p = 0) {v : α → ℂ} (hv : Kills p v)
    (hi : v i = 0) (hj : v j = 0) (t : ↥(edge p i j)) :
    W.extract c t v = W.extract c W.first v := by
  have step (u : ↥(edge p i j)) : W.extract c (W.prev u) v = W.extract c u v := by
    have ht := W.two_term (W.prev u) v hi hj
    rw [hv, W.next] at ht
    have he' := W.balance he u
    unfold extract
    linear_combination -(density p c i j (W.prev u)) * ht - v (W.L u) * he'
  obtain ⟨m, hm⟩ := W.cycle t
  rw [← hm]
  clear hm
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', step, ih]

end Wheel

end TensorFrontiers.TR10.Cubic.Normalize

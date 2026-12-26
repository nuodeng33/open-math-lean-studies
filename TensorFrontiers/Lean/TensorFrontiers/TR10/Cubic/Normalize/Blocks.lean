module

public import TensorFrontiers.TR10.Cubic.Normalize.Extension

/-! The mixed block of the extended cubic excludes extra rank-one squares and tangent directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] {H : Cube α} {p : κ → α → ℂ} {c : κ → ℂ}

def squares (p : κ → α → ℂ) :=
  Submodule.span ℂ (Set.range (fun t => sq (p t)))

/- The two mixed blocks identify the evaluations of the coefficients on
the original labels. The block on the new coordinates is always zero. -/
omit [DecidableEq κ] in
theorem blocks {Q : α ⊕ κ → α ⊕ κ → ℂ} (h : Q ∈ space H p) :
    ∃ x : α → ℂ,
      (∀ i t, Q (.inl i) (.inr t) = p t i * (p t ⬝ᵥ x)) ∧
      (∀ t u, Q (.inr t) (.inr u) = 0) ∧
      ((fun i j => Q (.inl i) (.inl j) - ∑ a, x a * H a i j) ∈ squares p) := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  rw [Fintype.sum_sum_type]
  refine ⟨fun i => u (.inl i), ?_, ?_, ?_⟩
  · intro i t
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extend, mul_zero,
      sum_const_zero, add_zero, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  · intro t v
    simp [Finset.sum_apply, extend]
  · apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun t => u (.inr t), ?_⟩
    funext i j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extend, sq,
      add_sub_cancel_left]

omit [DecidableEq κ] in
theorem only_squares {Q : α ⊕ κ → α ⊕ κ → ℂ} (hp : ∀ t, p t ≠ 0)
    (hH : Supported H p) (h : Q ∈ space H p) (hz : ∀ i t, Q (.inl i) (.inr t) = 0) :
    (fun i j => Q (.inl i) (.inl j)) ∈ squares p := by
  obtain ⟨x, hx, _, hsq⟩ := blocks h
  have ha (t : κ) : p t ⬝ᵥ x = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp t)
    exact (mul_eq_zero.mp ((hx i t).symm.trans (hz i t))).resolve_left hi
  simpa only [hH x ha, sub_zero] using hsq

omit [DecidableEq κ] in
theorem contract_identity (h : cubes c p = 0) (x : α → ℂ) (i j : α) :
    (∑ t, c t * (p t ⬝ᵥ x) * p t i * p t j) = 0 := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  have he : cubes c p a i j = 0 := by rw [h]; rfl
  calc
    _ = cubes c p a i j * x a := by
      rw [cubes, tri, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ = 0 := by rw [he, zero_mul]

omit [DecidableEq κ] in
theorem no_single (hc : ∀ f, c f ≠ 0) (hp : ∀ f, p f ≠ 0) (h : cubes c p = 0)
    (x : α → ℂ) (f : κ) (hx : ∀ t, t ≠ f → p t ⬝ᵥ x = 0) :
    p f ⬝ᵥ x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp f)
  have he := contract_identity h x i i
  rw [Fintype.sum_eq_single f (by intro t ht; simp [hx t ht])] at he
  by_contra hn
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hc f) hn) hi) hi he

omit [DecidableEq κ] in
theorem tangent_extra (hp : ∀ t, p t ≠ 0)
    (sep : ∀ f t, f ≠ t → ∃ i, p f i ≠ 0 ∧ p t i = 0)
    (hc : ∀ t, c t ≠ 0) (hr : cubes c p = 0) (f : κ) (x : α → ℂ) (y : κ → ℂ)
    (he : ∀ i t, p f i * y t = p t i * (p t ⬝ᵥ x)) : ∀ t, y t = 0 := by
  have hz (t : κ) (ht : t ≠ f) : y t = 0 := by
    obtain ⟨i, hi, hj⟩ := sep f t ht.symm
    have hh := he i t
    rw [hj, zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hi
  have ha : p f ⬝ᵥ x = 0 := by
    apply no_single hc hp hr x f
    intro t ht
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp t)
    have hh := he i t
    rw [hz t ht, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hi
  intro t
  by_cases ht : t = f
  · subst t
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hp f)
    have h' := he i f
    rw [ha, mul_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hi
  exact hz t ht

end TensorFrontiers.TR10.Cubic.Normalize

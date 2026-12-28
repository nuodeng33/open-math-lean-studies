import Mathlib.LinearAlgebra.Vandermonde

open scoped Classical
noncomputable section
namespace OrderWindow

variable {K : Type*} [CommRing K] [IsDomain K]

/-- This is the part common to a nonzero spectrum and the active values of a word.
The bound uses the number of distinct frequencies, not a count with multiplicities. -/
theorem shifted_injective (s : Finset K) (h0 : (0 : K) ∉ s)
    (w : K → K) (b : ℕ)
    (h : ∀ j < s.card, (∑ x ∈ s, w x * x^(b+j)) = 0) :
    ∀ x ∈ s, w x = 0 := by
  let e := s.equivFin.symm
  let v := fun i : Fin s.card => w (e i) * (e i).val ^ b
  let f := fun i : Fin s.card => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have e0 : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    have hz := h j.val j.isLt
    rw [← Finset.sum_coe_sort] at hz
    refine (Fintype.sum_equiv e _ (fun x : s => w x * x.val ^ (b + j.val)) ?_).trans hz
    intro i
    simp only [v, f, pow_add, mul_assoc]
  intro x hx
  have hx0 : x ≠ 0 := fun hv => h0 (hv ▸ hx)
  have ew := congrFun e0 (e.symm ⟨x,hx⟩)
  simp only [v, Equiv.apply_symm_apply, Pi.zero_apply] at ew
  exact (mul_eq_zero.mp ew).resolve_right (pow_ne_zero b hx0)

/-- A nonzero weighted mode cannot be hidden for a whole consecutive block. -/
theorem visible (s : Finset K) (h0 : (0 : K) ∉ s)
    (w : K → K) (b : ℕ) (hw : ∃ x ∈ s, w x ≠ 0) :
    ∃ j < s.card, (∑ x ∈ s, w x * x^(b+j)) ≠ 0 := by
  by_contra! h
  obtain ⟨x,hx,hn⟩ := hw
  exact hn (shifted_injective s h0 w b h x hx)

/-- Knowing one block identifies *all* weights for a fixed set of nonzero modes. -/
theorem recover (s : Finset K) (h0 : (0 : K) ∉ s)
    (w u : K → K) (b : ℕ)
    (h : ∀ j < s.card, (∑ x ∈ s, w x * x^(b+j)) =
                        ∑ x ∈ s, u x * x^(b+j)) :
    ∀ x ∈ s, w x = u x := by
  have he : ∀ j < s.card, (∑ x ∈ s, (w x - u x) * x^(b+j)) = 0 := by
    intro j hj
    simp_rw [sub_mul, Finset.sum_sub_distrib, h j hj, sub_self]
  intro x hx
  exact sub_eq_zero.mp (shifted_injective s h0 _ b he x hx)

/-- Consecutive zeros at the end force all earlier positive orders to vanish too. -/
theorem backward (s : Finset K) (h0 : (0 : K) ∉ s) (w : K → K) (b : ℕ)
    (h : ∀ j < s.card, (∑ x ∈ s, w x * x^(b+j)) = 0) (t : ℕ) :
    (∑ x ∈ s, w x * x^t) = 0 :=
  Finset.sum_eq_zero fun x hx => by rw [shifted_injective s h0 w b h x hx, zero_mul]

end OrderWindow
end

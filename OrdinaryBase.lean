module

public import BorderPersistence
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The exact two-node starting step of the IE28 §2 induction. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

theorem L_two_rigidity (c d : Fin 2 → ℝ) (hc : Function.Injective c)
    (h : (diagonal d * ordinaryL c).charpoly = X ^ Fintype.card (Fin 2)) :
    ∀ i, d i = d 0 := by
  have H := Matrix.trace_eq_neg_charpoly_coeff (diagonal d * ordinaryL c)
  rw [h] at H
  simp only [Fintype.card_fin, Polynomial.coeff_X_pow, show (2:ℕ)-1 ≠ 2 by decide,
    if_false, neg_zero] at H
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, ordinaryL_diag_all,
    Fin.sum_univ_two] at H
  simp only [sub_self, _root_.inv_zero, zero_add, add_zero] at H
  rw [show c 1 - c 0 = -(c 0-c 1) by ring, inv_neg, mul_neg,
    ← sub_eq_add_neg, ← sub_mul] at H
  have hz : (c 0-c 1)⁻¹ ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (hc.ne (by decide : (0 : Fin 2) ≠ 1)))
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hz)
  intro i
  fin_cases i
  · rfl
  · exact hd.symm

theorem L_two_proper_minors (c : Fin 2 → ℝ) (hc : Function.Injective c)
    (s : Set (Fin 2)) (hs : s.Nonempty) (hproper : s ≠ Set.univ) :
    principalMinor (ordinaryL c) s ≠ 0 := by
  classical
  have h : ∃ i, i ∉ s := by
    by_contra! h
    exact hproper (Set.eq_univ_of_forall h)
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,ha⟩ := hs
  have hab : a ≠ i := fun hg => hi (hg ▸ ha)
  have H : s = {j | j ≠ i} := by
    ext j
    constructor
    · exact fun hj hej => hi (hej ▸ hj)
    · intro hj
      have hcl : j = a := by
        change j ≠ i at hj
        fin_cases i <;> fin_cases j <;> fin_cases a <;> simp_all
      exact hcl ▸ ha
  rw [H]
  exact ordinaryL_maximal_minor c hc i

theorem L_two_base :
    (∀ s : Set (Fin 2), s.Nonempty → s ≠ Set.univ →
      principalMinor (ordinaryL (fun i : Fin 2 => (i.val : ℝ))) s ≠ 0) ∧
    (∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) →
      (diagonal p * ordinaryL (fun i : Fin 2 => (i.val : ℝ))).charpoly =
        X ^ Fintype.card (Fin 2) → ∃ a, ∀ i, p i = a) := by
  have hc : Function.Injective (fun i : Fin 2 => (i.val : ℝ)) :=
    fun _ _ H => Fin.ext (Nat.cast_injective H)
  exact ⟨L_two_proper_minors _ hc, fun p _ hp => ⟨p 0, L_two_rigidity _ p hc hp⟩⟩

#print axioms IE28.L_two_base

end
end IE28

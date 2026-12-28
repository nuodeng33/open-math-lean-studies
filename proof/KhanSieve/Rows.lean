module

public import KhanSieve.Cost

/-! Rows with fixed boundary coefficients and one optional pinned inner coordinate. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

variable {c d : K}

structure Row (V : Space K) (a : ℕ) (p : K[X]) (c : K) : Prop where
  mem : p ∈ V
  deg : p.natDegree ≤ a
  zero : p.coeff 0 = 0
  top : p.coeff a = c

omit [CharZero K] in
lemma from_clean (h : Clean V f) (he : f.natDegree = a) : Row V a f 1 := by
  subst a
  exact ⟨h.mem,le_rfl,h.zero,h.normal.coeff_natDegree⟩

omit [CharZero K] in
lemma Row.add (h : Row V a f c) (h' : Row V a g d) : Row V a (f+g) (c+d) :=
  ⟨V.add_mem h.mem h'.mem,(natDegree_add_le ..).trans (max_le h.deg h'.deg),
    by simp [h.zero,h'.zero],by rw [coeff_add,h.top,h'.top]⟩

omit [CharZero K] in
lemma Row.sub (h : Row V a f c) (h' : Row V a g d) : Row V a (f-g) (c-d) :=
  ⟨V.sub_mem h.mem h'.mem,(natDegree_sub_le ..).trans (max_le h.deg h'.deg),
    by simp [h.zero,h'.zero],by rw [coeff_sub,h.top,h'.top]⟩

omit [CharZero K] in
lemma Row.smul (h : Row V a f c) (d : K) : Row V a (d • f) (d*c) :=
  ⟨V.smul_mem d h.mem,(natDegree_smul_le ..).trans h.deg,
    by simp [h.zero],by simp [h.top]⟩

lemma Row.cost (h : Row V a p c) (df : Defined (generated s) V)
    (piv : Pivots V D) (hc : c ∈ generated s) : Cost s p (lower D a).card := by
  apply Cost.rows df piv h.mem
  intro j hj le
  by_cases hz : j = 0
  · right;rw [hz,h.zero]; exact (generated s).zero_mem
  by_cases ha : j = a
  · right;rw [ha,h.top]; exact hc
  have := h.deg
  exact .inl (Finset.mem_filter.mpr ⟨hj,by omega,by omega⟩)

lemma Row.free (h : Row V a p c) (df : Defined (generated s) V)
    (piv : Pivots V D) : Cost s p ((lower D a).card+1) := by
  refine (Cost.rows df piv h.mem (insert a (lower D a)) ?_).mono
    (Finset.card_insert_le ..)
  intro j hj le
  by_cases hz : j = 0
  · right;rw [hz,h.zero]; exact (generated s).zero_mem
  have := h.deg
  left
  simp only [Finset.mem_insert,lower,Finset.mem_filter,hj,true_and]
  omega

lemma Row.skip (h : Row V a p c) (df : Defined (generated s) V) (piv : Pivots V D)
    (hc : c ∈ generated s) (hj : x ∈ lower D a) (hx : p.coeff x ∈ generated s) :
    Cost s p ((lower D a).card-1) := by
  rw [← Finset.card_erase_of_mem hj]
  apply Cost.rows df piv h.mem
  intro j hm le
  by_cases hz : j = 0
  · right;rw [hz,h.zero]; exact (generated s).zero_mem
  by_cases ha : j = a
  · right;rw [ha,h.top]; exact hc
  by_cases he : j = x
  · right;rw [he];exact hx
  have := h.deg
  exact .inl (Finset.mem_erase.mpr ⟨he,Finset.mem_filter.mpr ⟨hm,by omega,by omega⟩⟩)

end
end MultiplicationBudget.KhanSieve

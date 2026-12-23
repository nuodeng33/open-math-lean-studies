module

public import KhanSieve.Rows

/-! Projective rescaling of a product of two rows vanishing at both ends. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

omit [CharZero K] in
lemma Row.inner (hf : Row V a f 0) (piv : Pivots V D) (hne : f ≠ 0) :
    ∃ j ∈ lower D a, f.coeff j ≠ 0 := by
  have hn : f.coeff f.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  refine ⟨f.natDegree,Finset.mem_filter.mpr ⟨piv.mem hf.mem hne,?_,?_⟩,hn⟩
  · by_contra! hz
    exact hn ((Nat.eq_zero_of_le_zero hz).symm ▸ hf.zero)
  exact lt_of_le_of_ne hf.deg (fun eq => hn (by rw [eq,hf.top]))

omit [CharZero K] in
lemma Row.scale_low (hf : Row V a f 0) (c : K) : Row V a (c • f) 0 := by
  simpa only [mul_zero] using hf.smul c

lemma Row.pinned (hf : Row V a f 0) (df : Defined (generated s) V) (piv : Pivots V D)
    (hj : x ∈ lower D a) (hne : f.coeff x ≠ 0) :
    Cost s ((f.coeff x)⁻¹ • f) ((lower D a).card-1) := by
  apply (hf.scale_low _).skip df piv (generated s).zero_mem hj
  simp [smul_eq_C_mul,hne]

lemma low_product (hf : Row V a f 0) (hg : Row V b g 0)
    (df : Defined (generated s) V) (piv : Pivots V D) :
    Cost s (f*g) ((lower D a).card+(lower D b).card-1) := by
  by_cases hn : f = 0
  · rw [hn,zero_mul];exact Cost.zero _ _
  obtain ⟨j,hj,ne⟩ := hf.inner piv hn
  have := Finset.card_pos.mpr ⟨_,hj⟩
  have id : f*g = ((f.coeff j)⁻¹ • f)*(f.coeff j • g) := by
    rw [smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ ne]
  rw [id]
  exact ((hf.pinned df piv hj ne).mul
    ((hg.scale_low _).cost df piv (generated s).zero_mem)).mono (by omega)

end
end MultiplicationBudget.KhanSieve

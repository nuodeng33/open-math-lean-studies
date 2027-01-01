module

public import LogRank.SlalomDescent

/-! Two intrinsic rank ceilings suffice. Either side may be the reusable register. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X] [Nonempty X]
    {v : X → H → ℝ} {w : X → L → ℝ} {b : ℝ} {p q k j l : ℕ}

variable {E F : ℕ} {ε ρ : ℝ}

omit [Nonempty X] in
theorem Acts.swap (h : Acts v w ε ρ) : Acts w v ε ρ := by
  obtain ⟨S,ht,ha,hi⟩ := h
  let z := Equiv.prodComm L H
  let T := S.submatrix z z
  have eq (i j : X) :
      T *ᵥ pair (w i) (v j) = (S *ᵥ pair (v j) (w i)) ∘ z := by
    unfold T
    rw [submatrix_mulVec_equiv]
    have he : pair (w i) (v j) ∘ z.symm = pair (v j) (w i) := by
      ext; simp [pair,z,mul_comm]
    rw [he]
  refine ⟨T,?_,?_,?_⟩
  · intro x
    change en (S.submatrix z z *ᵥ x) ≤ en x
    rw [submatrix_mulVec_equiv,en_comp]
    exact (ht _).trans_eq (en_comp z.symm _)
  · apply le_trans _ ha
    apply sum_le_sum
    intro i _
    have he : pair (w i) (v i) = pair (v i) (w i) ∘ z := by
      ext; simp [pair,z,mul_comm]
    rw [eq, he, ← Pi.sub_comp, en_comp]
  rw [sum_comm]
  apply le_trans _ hi
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by rw [eq, en_comp]

theorem rank_obstruction (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 2 ≤ b) (hk : 0 < k) (hp : (k+6)*q+4 ≤ p)
    (hrv : (listRank v : ℝ) ≤ b^E) (hrw : (listRank w : ℝ) ≤ b^F)
    (hk₀ : E*l ≤ k) (hq₀ : F*l+1 ≤ q)
    (hs : ∀ i < q, Stage v w l b (p*k^i)) : False := by
  have hb₁ : 1 ≤ b := by linarith
  refine obstruction hv hw hb hk hp ?_ ?_ hs
  · have h := power_rank w hrw (l*p)
    refine grow h ?_ (by positivity)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [hj, allowance_succ (zero_lt_one.trans_le hb₁), ← pow_mul, ← Nat.mul_assoc F]
    exact pow_le_pow_right₀ hb₁ (Nat.mul_le_mul_right _ (by omega))
  intro i _
  refine grow (power_rank v hrv (l*(p*k^i))) ?_ (by positivity)
  rw [← pow_mul, ← Nat.mul_assoc E]
  exact pow_le_pow_right₀ hb₁ (Nat.mul_le_mul_right _ hk₀)

end LogRank.Slalom

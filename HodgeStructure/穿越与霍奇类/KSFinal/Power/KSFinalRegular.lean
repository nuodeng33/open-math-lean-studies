import KSFinalModel

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : Module.Basis J K (even Q)) [Invertible (2:K)] [CharZero K]

namespace Frame
variable (B : Frame Q n)


omit [CharZero K] [Invertible (2:K)] in
theorem pair_spin_matrix (h : even Q) (g : spinGroup Q) :
    (LinearMap.toMatrix v v (leftAction g)).transpose *
      LinearMap.BilinForm.toMatrix v (pairing h) *
      LinearMap.toMatrix v v (leftAction g) =
      LinearMap.BilinForm.toMatrix v (pairing h) := by
  rw [← LinearMap.BilinForm.toMatrix_comp v v]
  apply congrArg (LinearMap.BilinForm.toMatrix v)
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact pairing_spin h g x y

omit [CharZero K] [Invertible (2:K)] in
theorem twist_exists (hn : 2 ≤ n) :
    ∃ h : even Q, IsUnit h.val ∧ reverse h.val = -h.val ∧
      h.val * ι Q (B.b 0) = ι Q (B.b 0) * h.val := by
  let i : Fin (n+1) := ⟨1,by omega⟩
  let j : Fin (n+1) := ⟨2,by omega⟩
  let h : even Q := ⟨ι Q (B.b i) * ι Q (B.b j), ι_mul_ι_mem_evenOdd_zero Q _ _⟩
  have hi : i ≠ 0 := by simp [i]
  have hj : j ≠ 0 := by simp [j]
  have hij : j ≠ i := by simp [i,j]
  refine ⟨h,(letter_unit _ (B.norm i)).mul (letter_unit _ (B.norm j)),?_,?_⟩
  · change reverse (ι Q (B.b i) * ι Q (B.b j)) = _
    rw [reverse.map_mul,reverse_ι,reverse_ι, ι_mul_ι_comm_of_isOrtho (B.orth hij)]
  · change ι Q (B.b i) * ι Q (B.b j) * ι Q (B.b 0) = _
    rw [mul_assoc,ι_mul_ι_comm_of_isOrtho (B.orth hj),mul_neg,← mul_assoc,
      ι_mul_ι_comm_of_isOrtho (B.orth hi),neg_mul,neg_neg,mul_assoc]

omit [CharZero K] [DecidableEq J] in
include B v in
theorem matrix_size : Fintype.card J = 2^n := by
  rw [← Module.finrank_eq_card_basis v,rank_even B.b _ (B.norm 0)]

open Forms

/-- On the even regular representation in every rank at least four,
    construct the skew form, prove its spin invariance, and recover the
    entire vector projector from the compressed four-form measurement. -/
theorem regular_recovery (hn : 3 ≤ n) :
    let F := B.matrices v (B.b 0) (B.norm 0)
    ∃ (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val),
      (∀ g : spinGroup Q, (LinearMap.toMatrix v v (leftAction g)).transpose * C.val *
         LinearMap.toMatrix v v (leftAction g) = C.val) ∧
      (∀ i, (F.E i).transpose * C.val = C.val * F.E i) ∧
      F.proj (tr K J) ∈ Algebra.adjoin K
        ({(adjoint C hc).mask,measure C hc (packet F C)} : Set (Module.End K (Square K J))) := by
  obtain ⟨h,hu,hh,hc⟩ := B.twist_exists (by omega)
  let C := (B.pairing_unit v h hu hh).unit
  have ht : C.val.transpose = -C.val := B.pairing_transpose v h hh
  have he := B.matrix_selfadjoint v h (B.b 0) (B.norm 0) hc
  have hj : 4 < Fintype.card J := by
    rw [B.matrix_size v]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    omega
  exact ⟨C,ht, pair_spin_matrix v h,he, generated _ C ht he hj⟩

end Frame
end
end KSFinal

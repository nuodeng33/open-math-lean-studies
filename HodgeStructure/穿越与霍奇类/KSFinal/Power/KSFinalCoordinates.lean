import KSFinalInvariant

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2:K)]

namespace Frame
variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (B : Frame Q n) (v : Module.Basis J K (even Q))

theorem coordinate (h : even Q) (u : M) (hu : Q u ≠ 0) (i : Fin (n+1)) (a b : J) :
    ((LinearMap.BilinForm.toMatrix v (pairing h)) * (B.matrices v u hu).E i) a b =
      coefficient h u (v a) (v b) (B.b i) := by
  rw [vector_matrix, ← LinearMap.BilinForm.toMatrix_compRight,
      LinearMap.BilinForm.toMatrix_apply]
  rfl

open Forms

/-- The coordinate array used by the contraction formula is exactly the
    inverse-form contraction. Individual axes need not be spin-invariant. -/
theorem four_coordinates (h : even Q) (u : M) (hu : Q u ≠ 0)
    (C : (Square K J)ˣ) (hc : C.val = LinearMap.BilinForm.toMatrix v (pairing h))
    (a b c d : J) :
    packet (B.matrices v u hu) C a b c d =
      B.fourForm h u (v a) (v b) (v c) (v d) := by
  rw [packet,fourForm,contracted,contracted,contracted]
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,halfWedge,hc,
    B.coordinate,inverse_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,mul_sub]
  rfl

variable [CharZero K]

/-- One common four-form simultaneously possesses a coordinate realization,
    spin invariance and a reconstruction of the original vector projector. -/
theorem common_packet (hn : 3 ≤ n) :
    let u := B.b 0
    let F := B.matrices v u (B.norm 0)
    ∃ (h : even Q) (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val),
      (∀ a b c d, packet F C a b c d = B.fourForm h u (v a) (v b) (v c) (v d)) ∧
      (∀ (g : spinGroup Q) (x y z t : even Q),
        B.fourForm h u (leftAction g x) (leftAction g y) (leftAction g z) (leftAction g t) =
        B.fourForm h u x y z t) ∧
      (∀ (D : Frame Q n) (x y z t : even Q),
        B.fourForm h u x y z t = D.fourForm h u x y z t) ∧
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
  exact ⟨h,C,ht,B.four_coordinates v h _ (B.norm 0) C rfl,
    fun g => B.four_invariant g h _, fun D => B.four_independent D h _, generated _ C ht he hj⟩

end Frame
end
end KSFinal

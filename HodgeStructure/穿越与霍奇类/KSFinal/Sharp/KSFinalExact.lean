import KSFinalFourSigns

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

namespace Frame
variable (B : Frame Q n)

open Forms
variable (v : Module.Basis J K (even Q)) [Invertible (2:K)]

open Polynomial
variable [CharZero K]

/-- On the very same positive-rank regular model, without amplification:
    the nonzero invariant alternating functional yields a projector, and
    the minimum polynomial degree for its compressed observation is d+1
    when d = n+1 is the quadratic rank. -/
theorem exact_regular (hn : 3 ≤ n) :
    let F := B.matrices v (B.b 0) (B.norm 0)
    let P := F.proj (tr K J)
    Fintype.card J = 2^n ∧
    ∃ (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val)
      (Ω : (even Q) [⋀^Fin 4]→ₗ[K] K),
      let R := measure C hc (slots v Ω)
      let H := (adjoint C hc).mask
      Ω ≠ 0 ∧ slots v Ω = packet F C ∧
      (∀ g : spinGroup Q, (LinearMap.toMatrix v v (leftAction g)).transpose * C.val *
          LinearMap.toMatrix v v (leftAction g) = C.val) ∧
      (∀ g : spinGroup Q, Ω.compLinearMap (leftAction g) = Ω) ∧
      (∀ x y : M, Q x = 1 → Q y = 1 → Q.IsOrtho x y →
        ∀ a b : K, a^2+b^2=1 → ∀ t : Fin 4 → even Q,
          Ω (fun i => a • t i + b • (period Q x y 1 * t i)) = Ω t) ∧
      P.range = Submodule.span K (Set.range F.E) ∧
      R 1 = (-(2*((n+1:ℕ):K))) • (1:Square K J) ∧
      P ∈ Algebra.adjoin K ({H,R} : Set (Module.End K (Square K J))) ∧
      (∃ p : Polynomial K, aeval R p * H = P ∧ p.natDegree = n+2) ∧
      (∀ p : Polynomial K, aeval R p * H = P → n+2 ≤ p.natDegree) := by
  let p : Fin (n+1) := ⟨1,by omega⟩
  let q : Fin (n+1) := ⟨2,by omega⟩
  let r : Fin (n+1) := ⟨3,by omega⟩
  have hp : p ≠ 0 := by simp [p]
  have hq : q ≠ 0 := by simp [q]
  have hr : r ≠ 0 := by simp [r]
  have hpq : p ≠ q := by simp [p,q]
  have hpr : p ≠ r := by simp [p,r]
  have hqr : q ≠ r := by simp [q,r]
  let h := B.biv p q
  have hu := B.biv_unit p q
  have hh := B.biv_reverse hpq
  have hc := B.biv_commute hp hq
  let F := B.matrices v (B.b 0) (B.norm 0)
  let C := (B.pairing_unit v h hu hh).unit
  have ht : C.val.transpose = -C.val := B.pairing_transpose v h hh
  have he := B.matrix_selfadjoint v h (B.b 0) (B.norm 0) hc
  have hj : 4 < Fintype.card J := by
    rw [B.matrix_size v]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    omega
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (Fin (n+1)) := ⟨0,p,hp.symm⟩
  let Ω := B.alternating h hh (B.b 0) hc
  have hslots : slots v Ω = packet F C := by
    funext a b c d
    rw [slots, B.four_coordinates v h _ (B.norm 0) C rfl]
    exact B.alternating_val h hh (B.b 0) hc _
  have hΩ : Ω ≠ 0 := by
    intro hz
    rw [hz] at hslots
    exact packet_nonzero F C ht he hj 0 hslots.symm
  have hspin (g : spinGroup Q) : Ω.compLinearMap (leftAction g) = Ω :=
    B.alternating_spin h hh _ hc g
  have h1 : tr K J 1 = (Fintype.card J:K) := Matrix.trace_one
  have hne : tr K J 1 ≠ 0 := by rw [h1]; exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨B.matrix_size v,C,ht,Ω,hΩ,hslots,pair_spin_matrix v h,hspin,?_,
    F.proj_range (tr K J) Matrix.trace_mul_comm hne,?_,?_,?_,?_⟩
  · intro x y hx hy hxy a b hab t
    obtain ⟨g,hg⟩ := spin_circle x y hx hy hxy a b hab
    have hs := DFunLike.congr_fun (hspin g) t
    simp only [AlternatingMap.compLinearMap_apply,hg] at hs
    exact hs
  · rw [hslots,axis_count F C ht he,Fintype.card_fin]
  · rw [hslots]
    exact generated F C ht he hj
  · rw [hslots]
    obtain ⟨f,hf,hd,_⟩ := measured_degree F C ht he hj
    rw [Fintype.card_fin] at hd
    exact ⟨f,hf,hd⟩
  · intro f hf
    rw [hslots,observe_packet F C ht he hne] at hf
    have hw := B.four_signs v p q r hp hq hr hpq hpr hqr C ht rfl
    have hl := F.degree_barrier (adjoint C ht) (tr K J) Matrix.trace_mul_comm
      (fun i => (adjoint_fixed C ht _).mpr (he i)) (adjoint_trace C ht) hw hne f hf
    rw [Fintype.card_fin] at hl
    exact hl

end Frame
end
end KSFinal

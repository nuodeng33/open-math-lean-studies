import KSFinalCircle
import KSFinalVisible

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : Module.Basis J K (even Q))

open Forms

def slots (Ω : (even Q) [⋀^Fin 4]→ₗ[K] K) : Fourth K J :=
  fun a b c d => Ω ![v a, v b, v c, v d]

variable [Invertible (2:K)] [CharZero K]

namespace Frame
variable (B : Frame Q n)

/-- The complete algebraic part of the four-form construction. The actual
    alternating functional and its coordinate array are linked in both the
    circle-invariance assertion and the reconstruction assertion. -/
theorem regular_packet (hn : 3 ≤ n) :
    let F := B.matrices v (B.b 0) (B.norm 0)
    ∃ (C : (Square K J)ˣ) (hc : C.val.transpose = -C.val)
      (Ω : (even Q) [⋀^Fin 4]→ₗ[K] K),
      Ω ≠ 0 ∧ slots v Ω = packet F C ∧
      (∀ g : spinGroup Q, (LinearMap.toMatrix v v (leftAction g)).transpose * C.val *
          LinearMap.toMatrix v v (leftAction g) = C.val) ∧
      (∀ g : spinGroup Q, Ω.compLinearMap (leftAction g) = Ω) ∧
      (∀ x y : M, Q x = 1 → Q y = 1 → Q.IsOrtho x y →
        ∀ a b : K, a^2+b^2=1 → ∀ t : Fin 4 → even Q,
          Ω (fun i => a • t i + b • (period Q x y 1 * t i)) = Ω t) ∧
      (F.proj (tr K J)).range = Submodule.span K (Set.range F.E) ∧
      F.proj (tr K J) ∈ Algebra.adjoin K
        ({(adjoint C hc).mask,measure C hc (slots v Ω)} : Set (Module.End K (Square K J))) := by
  obtain ⟨h,hu,hh,hc⟩ := B.twist_exists (by omega)
  let F := B.matrices v (B.b 0) (B.norm 0)
  let C := (B.pairing_unit v h hu hh).unit
  have ht : C.val.transpose = -C.val := B.pairing_transpose v h hh
  have he := B.matrix_selfadjoint v h (B.b 0) (B.norm 0) hc
  have hj : 4 < Fintype.card J := by
    rw [B.matrix_size v]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    omega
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
  refine ⟨C,ht,Ω,hΩ,hslots,pair_spin_matrix v h,hspin,?_,
    F.proj_range (tr K J) Matrix.trace_mul_comm hne,?_⟩
  · intro x y hx hy hxy a b hab t
    obtain ⟨g,hg⟩ := spin_circle x y hx hy hxy a b hab
    have hs := DFunLike.congr_fun (hspin g) t
    simp only [AlternatingMap.compLinearMap_apply,hg] at hs
    exact hs
  · rw [hslots]
    exact generated F C ht he hj

end Frame
end
end KSFinal

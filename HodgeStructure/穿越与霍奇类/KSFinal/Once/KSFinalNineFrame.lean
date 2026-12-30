import KSFinalAverage

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)

include hf hd hn

/-- In the rational 32-dimensional representation, removing any one
    distinguished axis does not change the commutant. -/
theorem same_commutant (j : I) : (eraseAxis F j).Z = F.Z := by
  apply SetLike.ext
  intro z
  constructor
  · intro hz
    have hv (i : I) (hi : i ≠ j) : F.τ i z = z :=
      (F.τ_fixed i z).mpr ((Subalgebra.mem_centralizer_iff K).mp hz (F.E i)
        ⟨⟨i, Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩,rfl⟩)
    have hw : F.signs {j} (z - F.τ j z) := by
      intro i
      rw [map_sub,F.τ_commute i j]
      by_cases hij : i = j
      · subst i
        rw [F.τ_involution, neg_sub]
        simp
      · rw [hv _ hij]
        simp [hij]
    have hj := F.nine_odd (adjoint C hc) hf (F.common_scalar C hc hf (Or.inr hd) hn)
      hd {j} _ hw (by simp)
    rw [F.mem_Z]
    intro i
    by_cases hi : i = j
    · subst i
      exact (sub_eq_zero.mp hj).symm
    · exact hv _ hi
  · intro hz
    rw [Z,Subalgebra.mem_centralizer_iff,Set.forall_mem_range]
    intro i
    exact (F.τ_fixed i.val z).mp ((F.mem_Z z).mp hz i.val)

theorem nine_center :
    (Module.finrank K F.Z = 4) ∧ ScalarCenter F.Z ∧ Nonempty (TraceFrame F.Z (tr K N) 4) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := ‹Nonempty I›
  let s := Finset.univ.erase j
  have h8 : Fintype.card s = 8 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,hd]
  rw [← F.same_commutant C hc hf hd hn j]
  have he : Fintype.card s % 2 = 0 := by rw [h8]
  have hr := (F.restrict s).center_rank h8 hn
  exact ⟨hr,(F.restrict s).scalarCenter_even he,(F.restrict s).matrixFrame he hr⟩

end Family

end
end KSFinal

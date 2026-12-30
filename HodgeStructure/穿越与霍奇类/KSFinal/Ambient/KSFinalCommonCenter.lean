import KSFinalAxisFixed

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 8 ∨ Fintype.card I = 9) (hn : Fintype.card N = 32)

include hd hn hf

theorem common_scalar (z : Square K N) (hz : z ∈ F.Z) (he : (adjoint C hc).ρ z = z) :
    ∃ c : K, c • (1 : Square K N) = z := by
  have hle : 8 ≤ (Finset.univ : Finset I).card := by rw [Finset.card_univ];omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hle
  have h8 : Fintype.card s = 8 := (Fintype.card_coe _).trans hs
  apply (F.restrict s).scalar_fixed C hc (fun i => hf i.val) h8 hn z _ he
  rw [Z,Subalgebra.mem_centralizer_iff,Set.forall_mem_range]
  intro i
  exact (F.τ_fixed i.val z).mp ((F.mem_Z z).mp hz i.val)

theorem common_skew :
    ∃ z : Square K N, z ∈ F.Z ∧ z ≠ 0 ∧ (adjoint C hc).ρ z = -z := by
  rcases hd with hd|hd
  · exact F.skew_center C hc hf hd hn
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := ‹Nonempty I›
  let s := Finset.univ.erase j
  have h8 : Fintype.card s = 8 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,hd]
  obtain ⟨z,hz,hne,he⟩ := (F.restrict s).skew_center C hc (fun i => hf i.val) h8 hn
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
  refine ⟨z,(F.mem_Z z).mpr ?_,hne,he⟩
  intro i
  by_cases hi : i=j
  · subst i
    exact (sub_eq_zero.mp hj).symm
  · exact hv _ hi

end Family
end
end KSFinal

import KSFinalOncePeriod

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



omit [Fintype I] [DecidableEq I] [Invertible (2:K)] [CharZero K] in
theorem product_criterion (a b : I) (z : Square K N) :
    F.E a * F.E b * z = z * (F.E a * F.E b) ↔ F.τ a z = F.τ b z := by
  have h : F.τ a (F.τ b z) * (F.E a * F.E b) = F.E a * F.E b * z := by
    rw [← mul_assoc,F.shift,mul_assoc,F.shift,mul_assoc]
  rw [← h]
  constructor
  · intro he
    have hh := ((F.isUnit a).mul (F.isUnit b)).mul_right_cancel he
    exact (congrArg (F.τ a) hh).symm.trans (F.τ_involution a _)
  · intro he
    rw [← he,F.τ_involution]

def shared (j : I) (x : Square K N) : Prop :=
  ∀ i, i ≠ j → ∀ k, k ≠ j → F.τ i x = F.τ k x

include hf hd hn

theorem shared_fixed (j : I) (z : Square K N)
    (h : ∀ i, i ≠ j → F.τ i z = z) : z ∈ F.Z := by
  rw [← F.same_commutant C hc hf hd hn j,Family.Z,Subalgebra.mem_centralizer_iff,
      Set.forall_mem_range]
  intro i
  exact (F.τ_fixed i.val _).mp (h i.val (Finset.mem_erase.mp i.property).1)

/-- The commutant of all orthogonal pairs off the marker, over the base field. -/
theorem shared_iff (j : I) (z : Square K N) :
    F.shared j z ↔ ∃ b ∈ F.Z, ∃ c ∈ F.Z, z = b + F.E j * c := by
  constructor
  · intro h
    have ht : (Finset.univ.erase j).card = 8 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hd]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase j).card by omega)
    have hj := (Finset.mem_erase.mp hi).1
    let b := (2:K)⁻¹ • (z + F.τ i z)
    let c := (2:K)⁻¹ • ((F.ν j)⁻¹ • (F.E j * (z - F.τ i z)))
    have hb : b ∈ F.Z := by
      apply F.shared_fixed C hc hf hd hn j
      intro k hk
      unfold b
      rw [map_smul,map_add,F.τ_commute,h k hk i hj,F.τ_involution,add_comm]
    have hc' : c ∈ F.Z := by
      apply F.shared_fixed C hc hf hd hn j
      intro k hk
      unfold c
      rw [map_smul,map_smul,F.τ_mul,F.τ_letter,ite_eq_right hk,map_sub,
        F.τ_commute,h k hk i hj,F.τ_involution,neg_mul,← mul_neg,neg_sub]
    refine ⟨b,hb,c,hc',?_⟩
    unfold b c
    rw [mul_smul_comm,mul_smul_comm,← mul_assoc,F.sq,smul_mul_assoc,one_mul,
      inv_smul_smul₀ (F.nz j),← smul_add,show z + F.τ i z + (z - F.τ i z) = z+z by abel,
      ← two_smul K,inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
  · rintro ⟨b,hb,c,hc',rfl⟩ i hi k hk
    rw [map_add,map_add,F.τ_mul,F.τ_mul, (F.mem_Z _).mp hb i,(F.mem_Z _).mp hb k,
      (F.mem_Z _).mp hc' i,(F.mem_Z _).mp hc' k,F.τ_letter,F.τ_letter,ite_eq_right hi,
      ite_eq_right hk]

end Family

end
end KSFinal

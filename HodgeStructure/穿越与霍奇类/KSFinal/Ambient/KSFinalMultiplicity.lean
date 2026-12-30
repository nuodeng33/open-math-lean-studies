import KSFinalCenterTrace

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hi : Fintype.card I = 8) (hn : Fintype.card N = 32)

set_option maxHeartbeats 1200000 in
private theorem sign_int :
    (∑ s : Finset (Fin 8), (-1 : ℤ)^(s.card*(s.card-1)/2)) = 16 := by
  decide +kernel

omit [DecidableEq I] [Invertible (2:K)] [CharZero K] in
include hi in
theorem sum_reverse_eight :
    (∑ s : Finset I, revSign K s.card) = 16 := by
  let e := (Fintype.equivFinOfCardEq hi).symm
  rw [← Equiv.sum_comp e.finsetCongr]
  simp only [Equiv.finsetCongr_apply, Finset.card_map,revSign]
  have h := congrArg (fun t : ℤ => (t:K)) sign_int
  push_cast at h
  exact h

omit [CharZero K] [Invertible (2:K)] in
private theorem rank_of_proj {X : Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (P : Module.End K X) (h : IsIdempotentElem P) :
    LinearMap.trace K _ P = (Module.finrank K P.range:K) :=
  ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr h).trace

include hi hn

omit [CharZero K] in
theorem center_rank : Module.finrank K F.Z = 4 := by
  have h := F.rank_central (by rw [hi])
  rw [hi,Module.finrank_matrix,Module.finrank_self,hn] at h
  omega

include hf

theorem center_trace :
    LinearMap.trace K _ (F.centerAdj (adjoint C hc) hf).ρ = -2 := by
  have h := F.full_trace (adjoint C hc) hf (by rw [hi])
  rw [skew_trace C hc,hn,sum_reverse_eight hi] at h
  apply mul_left_cancel₀ (show (16:K) ≠ 0 by norm_num)
  rw [← h]
  norm_num

theorem center_fixed_rank :
    Module.finrank K ((F.centerAdj (adjoint C hc) hf).mask.range) = 1 := by
  let R := F.centerAdj (adjoint C hc) hf
  have he : IsIdempotentElem R.mask := R.mask_idem
  have ht : LinearMap.trace K _ R.mask = (Module.finrank K R.mask.range:K) :=
    rank_of_proj R.mask he
  have hr : LinearMap.trace K _ R.ρ = -2 := F.center_trace C hc hf hi hn
  conv_lhs at ht => rw [Adjoint.mask,map_smul,map_add, LinearMap.trace_id,hr,
      F.center_rank hi hn, invOf_eq_inv,smul_eq_mul]
  apply Nat.cast_injective (R := K)
  change (Module.finrank K R.mask.range:K) = _
  rw [← ht]
  norm_num

theorem scalar_fixed (z : Square K N) (hz : z ∈ F.Z) (he : (adjoint C hc).ρ z = z) :
    ∃ c : K, c • (1 : Square K N) = z := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  let R := F.centerAdj (adjoint C hc) hf
  have h1 : R.ρ 1 = 1 := by
    have ht := R.reverse (1 : F.Z) (R.ρ 1)
    rw [one_mul,R.involutive,one_mul] at ht
    exact ht.symm
  have hu : (1 : F.Z) ∈ R.mask.range := ⟨1,R.mask_fixed h1⟩
  have hfz : R.ρ ⟨z,hz⟩ = ⟨z,hz⟩ := Subtype.ext he
  have hmem : (⟨z,hz⟩ : F.Z) ∈ R.mask.range := ⟨_,R.mask_fixed hfz⟩
  have hi' : R.mask.range = Submodule.span K {(1:F.Z)} :=
    eq_span_singleton_of_mem_of_finrank_eq_one (F.center_fixed_rank C hc hf hi hn) hu one_ne_zero
  rw [hi'] at hmem
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c,congrArg Subtype.val hc'⟩

theorem skew_center :
    ∃ z : Square K N, z ∈ F.Z ∧ z ≠ 0 ∧ (adjoint C hc).ρ z = -z := by
  let R := F.centerAdj (adjoint C hc) hf
  have h : ¬ ∀ z, R.ρ z = z := by
    intro hall
    have he : R.ρ = LinearMap.id := LinearMap.ext hall
    have ht : LinearMap.trace K _ R.ρ = -2 := F.center_trace C hc hf hi hn
    rw [he,LinearMap.trace_id,F.center_rank hi hn] at ht
    norm_num at ht
  obtain ⟨z,hz⟩ := not_forall.mp h
  refine ⟨(z - R.ρ z).val,(z - R.ρ z).property,?_,?_⟩
  · intro h0
    exact hz (sub_eq_zero.mp (show z-R.ρ z=0 from Subtype.ext h0)).symm
  · have he : R.ρ (z - R.ρ z) = -(z - R.ρ z) := by rw [map_sub,R.involutive,neg_sub]
    exact congrArg Subtype.val he

end Family
end
end KSFinal

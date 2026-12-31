import TorelliAll
noncomputable section
namespace Torelli
open Module LinearMap Submodule

variable {P V : Type*} [AddCommGroup P] [Module ℚ P] [AddCommGroup V] [Module ℚ V]

/-- A rational span assertion becomes actual membership up to a single
positive multiple. No closure of the subgroup in any topology is taken. -/
theorem clear {L : AddSubgroup P} {x : P}
    (h : x ∈ span ℚ (L : Set P)) : ∃ k : ℕ, 0 < k ∧ k • x ∈ L := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,Nat.one_pos,by rw [one_smul]; exact hx⟩
  | zero => exact ⟨1,Nat.one_pos,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨k,hk,u⟩ := a
    obtain ⟨l,hl,w⟩ := b
    refine ⟨k*l,Nat.mul_pos hk hl,?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm l k, mul_smul]
    exact L.add_mem (L.nsmul_mem u l) (L.nsmul_mem w k)
  | smul q x _ a =>
    obtain ⟨k,hk,u⟩ := a
    refine ⟨q.den*k,Nat.mul_pos q.den_pos hk,?_⟩
    rw [mul_smul,smul_comm k q,← Nat.cast_smul_eq_nsmul ℚ q.den,← mul_smul,
      Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem u _

def normalized (R : Submodule ℚ (P →ₗ[ℚ] V)) (N : V →ₗ[ℚ] V) : Prop :=
  ∀ a ∈ R, N.comp a ∈ R

theorem stable_span {L : AddSubgroup (P →ₗ[ℚ] V)} (N : V →ₗ[ℚ] V)
    (h : ∀ a ∈ L, N.comp a ∈ L) : normalized (span ℚ (L : Set (P →ₗ[ℚ] V))) N := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero => simp
  | add x y _ _ u w => rw [LinearMap.comp_add]; exact Submodule.add_mem _ u w
  | smul a x _ u => rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ _ u

theorem take_difference {R : Submodule ℚ (P →ₗ[ℚ] V)}
    {N : V →ₗ[ℚ] V} (h : normalized R N) : normalized R (N - LinearMap.id) := by
  intro a ha
  rw [LinearMap.sub_comp,LinearMap.id_comp]
  exact R.sub_mem (h a ha) ha

end Torelli

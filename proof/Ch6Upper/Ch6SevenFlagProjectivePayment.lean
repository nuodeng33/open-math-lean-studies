module
public import Ch6Upper.Ch6SevenFlagFee

@[expose] public section

/-! The exceptional direction is projectivized over the already recorded
field. Six known directions cost no more than five new scalars modulo
the old subspace. No geometric rank assumption about the directions is
needed. The explicit paid-square product expansion is a separate lemma. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds

noncomputable section
variable {K : Type} [Field K] [CharZero K]
  {V : Space K} {s : Finset K} {p v : K[X]}

theorem record_six_direction (df : Defined (generated s) V)
    (hv : v∈V) (hp : p∉V) (B : Fin 6→K[X])
    (hB : ∀ i, Over (generated s) (B i)) (c : Fin 6→K)
    (he : p-v=∑ i, c i • B i) :
    ∃ t : Finset K, t.card ≤ s.card+5 ∧ Defined (generated t) (adjoin V p) := by
  classical
  have hnon : ∃ i, c i≠0 := by
    by_contra! h
    apply hp
    have hz : p-v=0 := by simpa [h] using he
    rwa [sub_eq_zero.mp hz]
  obtain ⟨j,hj⟩ := hnon
  let d : Fin 6→K := fun i=>c i / c j
  let t := s ∪ (Finset.univ.erase j).image d
  let q : K[X] := ∑ i, d i • B i
  have hst : generated s ≤ generated t :=
    generated_mono (show s⊆t from Finset.subset_union_left)
  have hd : ∀ i, d i∈generated t := by
    intro i
    by_cases hi : i=j
    · subst i
      simp [d,hj]
    exact in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem d
      (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)))
  have hq : Over (generated t) q := by
    intro n
    unfold q
    rw [finsetSum_coeff]
    apply (generated t).sum_mem
    intro i _
    rw [smul_eq_C_mul,coeff_C_mul]
    exact (generated t).mul_mem (hd i) (hst (hB i n))
  have hscale : c j • q=p-v := by
    rw [he]
    unfold q
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    congr 1
    dsimp [d]
    field_simp
  have hadj : adjoin V p=adjoin V q := by
    rw [adjoin_sub p hv,←hscale,adjoin,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hj)]
    rfl
  have hsize : ((Finset.univ.erase j : Finset (Fin 6)).image d).card ≤ 5 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
  exact ⟨t,(Finset.card_union_le ..).trans (Nat.add_le_add_left hsize _),
    hadj ▸ (df.mono hst).extend hq⟩

#print axioms record_six_direction
end
end MF25.SevenFlag

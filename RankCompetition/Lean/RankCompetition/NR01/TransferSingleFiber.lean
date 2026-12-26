module

public import RankCompetition.NR01.TransferFiberCount

/-! Positions in the unshifted slice can be counted after a
single mass normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {I : Type*} [Fintype I] {n : ℕ} [NeZero n]
  {A : Map n I} {W : Finset (Fin n)}

theorem single_count (hn : 3 ≤ n) (ha : Positive A)
    (hw : ∀ i ∈ W, ∃ x, (∀ j, 0 ≤ x j) ∧ A x = column i.rev) :
    (W.card : ℝ) ≤ goldenRatio^(Fintype.card I) := by
  rcases W.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
  · simpa using pow_nonneg goldenRatio_pos.le (Fintype.card I)
  obtain ⟨b,_,hb⟩ := hw a ha'
  let L := (hull n ⊓ (mass n).ker).comap A
  let J := Points L b
  have he (i) (hi : i ∈ W) :
      ∃ z : J, point n (A z.val) = root i.rev := by
    obtain ⟨x,hx,hx'⟩ := hw i hi
    have ht : x-b ∈ L := by
      change A (x-b) ∈ hull n ⊓ (mass n).ker
      rw [map_sub,hx',hb]
      exact ⟨(hull n).sub_mem (column_mem _) (column_mem _),
        LinearMap.mem_ker.mpr (by rw [map_sub,mass_column hn,mass_column hn,sub_self])⟩
    obtain ⟨z,hz⟩ := vertex_above (W := L) (b := b) (x := x) ⟨ht,hx⟩
    have hu : A (z.val-b) ∈ hull n ⊓ (mass n).ker := z.property.1.1
    rw [map_sub,hb,Submodule.mem_inf,LinearMap.mem_ker,map_sub,mass_column hn,sub_eq_zero] at hu
    have hmem := ((hull n).sub_mem_iff_left (column_mem a.rev)).mp hu.1
    exact ⟨z,exposed hn _ hmem hu.2 (fun j hj =>
      zero_transfer ha hx hz (by rw [hx'];exact hj))⟩
  choose z hz using (fun i : W => he i i.property)
  have hi : Function.Injective z := by
    intro i j h
    have hu := hz i
    rw [h,hz j] at hu
    have hh := congrArg Fin.rev (root_inj n hu)
    exact Subtype.ext (by simpa using hh.symm)
  have ht := Fintype.card_le_of_injective z hi
  rw [Fintype.card_coe] at ht
  have hh := (vertices_reversible L b).golden (B := univ) (fun _ => subset_univ _)
  exact (Nat.cast_le.mpr ht).trans (by simpa only [card_univ] using hh)

omit [Fintype I] in
lemma unshift {y : Fin n → ℝ} (hn : 3 ≤ n) (ha : Positive A)
    {x : I → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) {i : Fin n} (he : A x + y = column i.rev)
    (hh : A x ∈ hull n) (hne : A x ≠ 0) :
    ∃ z, (∀ j, 0 ≤ z j) ∧ A z = column i.rev := by
  have hp := wave_mass hn hh (ha x hx) hne
  have hz (j) (hj : column i.rev j = 0) : A x j = 0 :=
    ((add_eq_zero_iff_of_nonneg (ha x hx j) (hy j)).mp ((congrFun he j).trans hj)).1
  exact ⟨(mass n (A x))⁻¹ • x,fun _ => mul_nonneg (inv_pos.mpr hp).le (hx _),
    by rw [map_smul];exact wave_projection hn hh (ha x hx) hne hz⟩

end RankCompetition.NR01.Transfer.Fibers

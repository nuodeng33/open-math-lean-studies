module

public import StructureCompetition.BinaryForms.ArcPacking

/-! Summing arc lengths and applying the arithmetic–geometric mean to the selected derivative values. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem length_sum (hs : S.Nonempty) :
    ∑ u∈gaps S, (u.2-u.1)=S.max' hs-S.min' hs := by
  induction S using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert t S hl ih =>
    by_cases h : S.Nonempty
    · have hv : (S.max' h,t)∉gaps S := fun g => (hl _ (gap_mem.mp g).right).false
      rw [gap_last h hl,Finset.sum_insert hv,ih h,Finset.max'_insert _ _ h,Finset.min'_insert _ _ h,
        max_eq_left (hl _ (S.max'_mem h)).le,min_eq_right (hl _ (S.min'_mem h)).le]
      ring
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    have he : gaps {t}=∅ := Finset.card_eq_zero.mp (by rw [gap_card];simp)
    simp [he]

theorem CriticalFrame.length_bound (h : CriticalFrame d P b S) :
    ∑ u∈fullArcs d P b S, (u.2-u.1)≤π := by
  classical
  have hs : (insert b S).Nonempty := Finset.insert_nonempty _ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ hv _ => sub_nonneg.mpr (gap_mem.mp hv).lt.le)).trans ?_
  rw [length_sum hs]
  linarith only [(h.bounds _ ((insert b S).max'_mem hs)).2,(h.bounds _ ((insert b S).min'_mem hs)).1]

theorem finite_amgm {ι : Type*} {T : Finset ι} (ht : T.Nonempty) (w : ι → ℝ)
    (hw : ∀ i∈T, 0≤w i) :
    ∏ i∈T, w i≤((∑ i∈T, w i)/T.card)^T.card := by
  have hp : 0<(T.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  have he := geom_mean_le_arith_mean T (fun _ => 1) w (fun _ _ => zero_le_one)
    (by simpa using hp) hw
  simp only [rpow_one,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  have hv := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hw) _) he T.card
  rwa [Real.rpow_inv_natCast_pow (Finset.prod_nonneg hw) (Finset.card_pos.mpr ht).ne'] at hv

theorem CriticalFrame.large_product (h : CriticalFrame d P b S)
    (hn : (fullArcs d P b S).Nonempty) :
    let A := fullArcs d P b S
    ∃ ξ : ℝ × ℝ → ℝ, (∀ u∈A, ξ u∈Ioo u.1 u.2) ∧
      (2*A.card/π:ℝ)^A.card ≤ ∏ u∈A, |traceForm d (rotor d P) (ξ u)| := by
  let A := fullArcs d P b S
  choose! ξ hx he using fun u (hu : u∈A) => (h.arc hu).sample
  refine ⟨ξ,hx,?_⟩
  have hp : 0<(A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have ht (u) (hu : u∈A) : 0≤u.2-u.1 := sub_nonneg.mpr (h.arc hu).lt.le
  have hv := (finite_amgm hn _ ht).trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg ht)
    hp.le) (div_le_div_of_nonneg_right h.length_bound hp.le) A.card)
  have hm := mul_le_mul_of_nonneg_left hv (Finset.prod_nonneg
    (fun u (_ : u∈A) => abs_nonneg (traceForm d (rotor d P) (ξ u))))
  rw [←Finset.prod_mul_distrib,Finset.prod_congr rfl he,Finset.prod_const] at hm
  rw [show 2*A.card/π=2/(π/A.card) by field_simp,div_pow,div_le_iff₀ (by positivity)]
  exact hm

end
end StructureCompetition.BinaryForms

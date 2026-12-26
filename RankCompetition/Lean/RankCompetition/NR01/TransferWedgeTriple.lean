module

public import RankCompetition.NR01.TransferWedgeOrder
public import RankCompetition.NR01.TransferCutHarmonics

/-! Every three-by-three selection has rank three. The label
set transmitting between such row and column sets therefore
requires at least three elements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge
open RankCompetition.NR01.Odd Odd.Gon Odd.Slice

variable {n r : ℕ}

lemma wave_test (φ : Fibers.Functional n) : (fun i => φ (column i)) ∈ hull n := by
  let E : Fin n → Fin n → ℝ := fun i => Pi.single i (1:ℝ)
  have he : (fun i => φ (column i)) = ∑ j, φ (E j) • column j := by
    ext i
    have h₁ : column i = ∑ j, column i j • E j := by
      ext j
      simp [E,Pi.single_apply,Finset.sum_apply]
    change φ (column i) = _
    rw [h₁,map_sum,Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    exact congrArg _ (Gon.symm j i)
  rw [he]
  exact (hull n).sum_mem fun _ _ => (hull n).smul_mem _ (column_mem _)

lemma rows_span (hn : 3 ≤ n) {R : Finset (Fin n)} (hr : 3 ≤ R.card)
    {L : Submodule ℝ (Fin n → ℝ)} (h : ∀ i ∈ R, slack n i ∈ L) :
    hull n ≤ L := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,rfl⟩
  change column i ∈ L
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have hv : ∀ j ∈ R.image Fin.rev, φ (column j) = 0 := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have he : column k.rev = slack n k := funext fun l =>
      (Gon.symm l k.rev).trans (by rw [← rev_entry,Fin.rev_rev])
    rw [he]
    exact (L.mem_dualAnnihilator φ).mp hφ _ (h k hk)
  have hc : 3 ≤ (R.image Fin.rev).card :=
    by rwa [card_image_of_injective _ Fin.rev_injective]
  exact congrFun (Cuts.wave_three hn (wave_test φ) hc hv) i

lemma compressed_three (hn : 3 ≤ n) {R C : Finset (Fin n)}
    (hr : 3 ≤ R.card) (hc : 3 ≤ C.card) {B : Finset (Fin r)}
    {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (he : ∀ i ∈ R, ∀ j ∈ C, slack n i j = ∑ k ∈ B, u i k * v k j) :
    3 ≤ B.card := by
  let E := evalOn (Fin n) C
  let D := fun k : B => fun j : C => v k.val j.val
  let L := Submodule.span ℝ (Set.range D)
  have ht : hull n ≤ L.comap E := by
    apply rows_span hn hr
    intro i hi
    change E (slack n i) ∈ L
    have hh : E (slack n i) = ∑ k : B, u i k.val • D k := by
      ext j
      change slack n i j.val = _
      rw [he i hi _ j.property,Finset.sum_apply,
        sum_subtype B (fun _ => Iff.rfl) (fun k => u i k * v k j.val)]
      rfl
    rw [hh]
    exact L.sum_mem fun k _ => L.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
  have h₁ : Determines (hull n) C :=
    fun _ hv hz => Cuts.wave_three hn hv hc hz
  let f : hull n →ₗ[ℝ] L := (restr (hull n) C).codRestrict L fun x => ht x.property
  have hi : Function.Injective f := fun _ _ h =>
    h₁.inj (congrArg (fun z : L => z.val) h)
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  rw [Gon.hull_dim hn] at hu
  have hv : finrank ℝ L ≤ B.card := by
    simpa only [Fintype.card_coe,Set.finrank,L] using (finrank_range_le_card D)
  exact hu.trans hv

end RankCompetition.NR01.Transfer.Wedge

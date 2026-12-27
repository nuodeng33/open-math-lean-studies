module

public import RankCompetition.NR01.TransferTenThrough
public import RankCompetition.NR01.TransferTenFamilies

/-! Choose a least frequent facet when all pairs occur. If a
pair is missing, delete a facet at one of its endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

lemma adjacent_iff {I : Type*} [Fintype I] {U : Submodule ℝ (I → ℝ)} {c : I → ℝ}
    {i j : I} : j ∈ adjacent U c i ↔
      j ≠ i ∧ ∃ x : Points U c, i ∈ active x.val ∧ j ∈ active x.val := by
  simp [adjacent]

def frequency (A : Collection (Fin 10)) (i : Fin 10) :=
  (A.filter fun S => i ∈ S).card

lemma frequency_eq (W : Submodule ℝ V10) (b : V10) (a : Fin 10) :
    frequency (masks W b) a = (fixedAt W b a).card := by
  have he : (masks W b).filter (fun S => a ∈ S) =
      (fixedAt W b a).image (fun u => active u.val) := by
    ext S
    rw [mem_filter,mem_masks,mem_image]
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩
      exact ⟨x,mem_fixedAt.mpr hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,mem_fixedAt.mp hx⟩
  rw [frequency,he,card_image_of_injective _ (active_injective W b)]

structure Chosen (W : Submodule ℝ V10) (b : V10) (a : Fin 10) : Prop where
  many : 39 ≤ Fintype.card (Points W b)
  size : 2 * (fixedAt W b a).card ≤ Fintype.card (Points W b)
  pairs : 2 * through W b 2 a + 24 ≤ Fintype.card (Points W b)
  least : Fintype.card (Points W b) = 42 → ∀ i, (fixedAt W b a).card ≤ (fixedAt W b i).card

theorem Input.choose (H : Input W b) (hn : 39 ≤ Fintype.card (Points W b)) :
    ∃ a, Chosen W b a := by
  rcases (counts H.gen H.ray H.dim hn).2 with ⟨he,hp⟩|⟨he,_⟩
  · have hs := through_sum W b 2
    obtain ⟨a,_,ha⟩ := univ.exists_min_image (through W b 2) univ_nonempty
    have hh : ∑ _i : Fin 10, through W b 2 a ≤ ∑ i, through W b 2 i := sum_le_sum ha
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    have ht : through W b 2 a ≤ 8 := by omega
    have hu := at_most_twenty H.gen H.ray H.dim a ht
    exact ⟨a,hn,by omega,by omega,fun h => False.elim (by omega)⟩
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun i => (fixedAt W b i).card) univ_nonempty
  have hs := fixed_sum H.gen H.dim
  have hh : ∑ _i : Fin 10, (fixedAt W b a).card ≤ ∑ i, (fixedAt W b i).card := sum_le_sum ha
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hu : adjacent W b a ⊆ univ.erase a := by
    intro i hi
    exact mem_erase.mpr ⟨(adjacent_iff.mp hi).1,mem_univ _⟩
  have hv := card_le_card hu
  rw [← through_two,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hv
  exact ⟨a,hn,by omega,by omega,fun _ i => ha i (mem_univ _)⟩

end RankCompetition.NR01.Odd.Ten.CapGeometry

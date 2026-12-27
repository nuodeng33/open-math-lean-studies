module

public import RankCompetition.NR01.CapFeatures
public import RankCompetition.NR01.CapShape

/-!
The auxiliary names list contains every possible active set. The proof checks both retained five-sets and inserted boundary ridges.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

open CapGeometry

theorem original_name {p : ℕ} {Y : Finset (Fin 9)} (hy : Y ∈ maskRest p w) :
    code (Y.image Fin.castSucc) ∈ allNames p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  rw [code_cast]
  exact List.mem_flatMap.mpr
    ⟨i.val,List.mem_range.mpr i.isLt,List.mem_cons.mpr (Or.inl (core_eq _ _).symm)⟩

theorem add_name {p : ℕ} {R : Finset (Fin 9)} (hy : R ∈ rim (maskPart p w))
    (hc : ∀ j : Fin 30, (maskCell p j).card = 5) :
    code (front R) ∈ allNames p := by
  obtain ⟨hr,hh⟩ := mem_rim.mp hy
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < (hits (maskPart p w) R).card by omega)
  obtain ⟨hm,hs⟩ := mem_hits.mp hY
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  obtain ⟨j,hj,_,he⟩ := unique_out hs hr (hc i)
  refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  dsimp only
  rw [core_eq]
  refine List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j.val,?_,?_⟩))
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),(test_code _ _).mpr hj⟩
  have hj' : j.castSucc ∈ (maskCell p i).image Fin.castSucc := mem_image_of_mem _ hj
  rw [← code_cast (maskCell p i),← Fin.val_castSucc j,← omit_at hj']
  rw [front,code_insert,Fin.val_last,← he,image_erase (Fin.castSucc_injective 9)]
  rfl

def completeRow (p : ℕ) :=
  (List.range 30).all fun i => (keys (core p i)).length == 5

theorem from_row (hp : completeRow p) (i : Fin 30) : (maskCell p i).card = 5 := by
  have h := List.all_eq_true.mp hp i.val (List.mem_range.mpr i.isLt)
  rw [beq_iff_eq,core_eq,← code_cast,keys_length,decode_code,
    card_image_of_injective _ (Fin.castSucc_injective 9)] at h
  exact h

theorem packed_iff {ns : List ℕ} {i : ℕ} : hit i (packedNames ns) ↔ i ∈ ns := by
  rw [packedNames,hit_any]
  simp [hit,Nat.testBit_two_pow]

theorem name_mem {ns : List ℕ} (hp : completeRow p) (h : namesFit p ns)
    (hx : X ∈ maskSets p w) : code X ∈ ns := by
  have hm : code X ∈ allNames p := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨R,hR,rfl⟩ := mem_image.mp hx
      exact original_name hR
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hx
    exact add_name hR (from_row hp)
  simp only [namesFit,Bool.and_eq_true] at h
  exact packed_iff.mp (List.all_eq_true.mp h.2 _ hm)

end RankCompetition.NR01.Odd.Ten.Verify

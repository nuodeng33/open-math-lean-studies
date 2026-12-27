module

public import RankCompetition.NR01.CapLook

/-!
The parallel membership test agrees with the family reconstructed in the deletion theorem on every five-element set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine CapGeometry
variable {p w t : ℕ} {bs : List Chunk} {X : Finset (Fin 10)}

def front (R : Finset (Fin 9)) : Finset (Fin 10) := insert (Fin.last 9) (R.image Fin.castSucc)

theorem last_out (R : Finset (Fin 9)) : Fin.last 9 ∉ R.image Fin.castSucc := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  exact Fin.castSucc_ne_last i e

theorem front_inj : Function.Injective front := by
  intro R T h
  have he := congrArg (fun A : Finset (Fin 10) => A.erase (Fin.last 9)) h
  simp only [front,erase_insert (last_out _)] at he
  exact image_injective (Fin.castSucc_injective 9) he

theorem code_front (R : Finset (Fin 9)) : code (front R) = 2^9 + code R := by
  rw [front,code_insert,code_cast,Fin.val_last]
  simpa using (Nat.two_pow_add_eq_or_of_lt (code_lt R) 1).symm

theorem as_front (h : Fin.last 9 ∈ X) : ∃ R, front R = X := by
  refine ⟨univ.filter (fun i : Fin 9 => i.castSucc ∈ X),?_⟩
  ext i
  cases i using Fin.lastCases with
  | last => exact iff_of_true (mem_insert_self _ _) h
  | cast j =>
    rw [front,mem_insert,or_iff_right (Fin.castSucc_ne_last _),
      (Fin.castSucc_injective 9).mem_finset_image]
    simp

theorem old_mem (R : Finset (Fin 9)) :
    R.image Fin.castSucc ∈ maskSets p w ↔ R ∈ maskRest p w := by
  rw [maskSets,mem_union,mem_image]
  constructor
  · rintro (⟨T,hT,h⟩|h)
    · exact (image_injective (Fin.castSucc_injective 9) h) ▸ hT
    obtain ⟨T,_,he⟩ := mem_image.mp h
    exact False.elim (last_out R (he ▸ mem_insert_self _ _))
  exact fun h => Or.inl ⟨R,h,rfl⟩

theorem new_mem (R : Finset (Fin 9)) :
    front R ∈ maskSets p w ↔ R ∈ rim (maskPart p w) := by
  rw [maskSets,mem_union,mem_image]
  constructor
  · rintro (⟨T,_,h⟩|h)
    · apply False.elim
      apply last_out T
      rw [h]
      exact mem_insert_self _ _
    obtain ⟨T,hT,he⟩ := mem_image.mp h
    exact front_inj he ▸ hT
  exact fun h => Or.inr (mem_image.mpr ⟨R,h,rfl⟩)

theorem see_iff (b : BitRow bs w t) (p : ℕ) (hX : X.card = 5) :
    hit t (see p bs (code X)) ↔ X ∈ maskSets p w := by
  by_cases h : Fin.last 9 ∈ X
  · obtain ⟨R,rfl⟩ := as_front h
    rw [front,card_insert_of_notMem (last_out _),card_image_of_injective _ (Fin.castSucc_injective 9)] at hX
    have hr : R.card = 4 := by omega
    have hc : code R < 512 := code_lt R
    rw [new_mem,mem_rim,and_iff_right hr,see,code_front,ite_eq_right (by omega),
      show (2^9 + code R)%512 = code R by omega]
    exact boundary_test b p R
  let R := univ.filter fun i : Fin 9 => i.castSucc ∈ X
  have hx : R.image Fin.castSucc = X := by
    ext i
    cases i using Fin.lastCases with
    | last => exact iff_of_false (last_out R) h
    | cast j =>
      rw [(Fin.castSucc_injective 9).mem_finset_image]
      simp [R]
  rw [← hx,old_mem,see,code_cast,ite_eq_left (show code R < 512 from code_lt R),old_test b]
  simp [code_inj.eq_iff]

end RankCompetition.NR01.Odd.Ten.Verify

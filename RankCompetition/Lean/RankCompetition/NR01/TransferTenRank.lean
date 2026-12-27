module

public import RankCompetition.NR01.TransferTenFrequency

/-! At each old label count the surviving cells and the new
boundary cells separately. The cutting label distinguishes
the two families. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i : ℕ} {S : Finset Ix} {x : Layer} {A : NineSets}

def lowPart (A : NineSets) : Collection (Fin 10) :=
  A.image fun U => U.image Fin.castSucc

def highPart (A : NineSets) : Collection (Fin 10) := A.image raised

lemma low_absent {T : Finset (Fin 10)} (h : T ∈ lowPart A) : Fin.last 9 ∉ T := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp h
  intro h'
  obtain ⟨j,_,he⟩ := mem_image.mp h'
  exact Fin.castSucc_ne_last _ he

lemma high_present {T : Finset (Fin 10)} (h : T ∈ highPart A) : Fin.last 9 ∈ T := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp h
  exact mem_insert_self _ _

lemma raised_injective : Function.Injective raised := by
  intro U V he
  have hu : Fin.last 9 ∉ U.image Fin.castSucc := low_absent (A:={U}) (mem_image_of_mem _
    (mem_singleton_self _))
  have hv : Fin.last 9 ∉ V.image Fin.castSucc := low_absent (A:={V}) (mem_image_of_mem _
    (mem_singleton_self _))
  have h := congrArg (fun Z : Finset (Fin 10) => Z.erase (Fin.last 9)) he
  simp only [raised,erase_insert hu,erase_insert hv] at h
  exact image_injective (Fin.castSucc_injective 9) h

lemma low_frequency (A : NineSets) (j : Fin 9) :
    frequency (lowPart A) j.castSucc = (hits A {j}).card := by
  have he : (lowPart A).filter (fun T => j.castSucc ∈ T) = lowPart (hits A {j}) := by
    ext U
    rw [mem_filter,lowPart,lowPart,mem_image,mem_image]
    constructor
    · rintro ⟨⟨V,hV,rfl⟩,hj⟩
      exact ⟨V,mem_hits.mpr ⟨hV,singleton_subset_iff.mpr
        ((Fin.castSucc_injective 9).mem_finset_image.mp hj)⟩,rfl⟩
    rintro ⟨V,hV,rfl⟩
    exact ⟨⟨V,(mem_hits.mp hV).1,rfl⟩,mem_image_of_mem _ (singleton_subset_iff.mp
      (mem_hits.mp hV).2)⟩
  rw [CapGeometry.frequency,he,lowPart,card_image_of_injective _ (image_injective (Fin.castSucc_injective 9))]

lemma high_frequency (A : NineSets) (j : Fin 9) :
    frequency (highPart A) j.castSucc = (hits A {j}).card := by
  have he : (highPart A).filter (fun T => j.castSucc ∈ T) = highPart (hits A {j}) := by
    ext U
    rw [mem_filter,highPart,highPart,mem_image,mem_image]
    constructor
    · rintro ⟨⟨V,hV,rfl⟩,hj⟩
      have hj' := (mem_insert.mp hj).resolve_left (Fin.castSucc_ne_last _)
      exact ⟨V,mem_hits.mpr ⟨hV,singleton_subset_iff.mpr
        ((Fin.castSucc_injective 9).mem_finset_image.mp hj')⟩,rfl⟩
    rintro ⟨V,hV,rfl⟩
    exact ⟨⟨V,(mem_hits.mp hV).1,rfl⟩,mem_insert_of_mem (mem_image_of_mem _ (singleton_subset_iff.mp
      (mem_hits.mp hV).2))⟩
  rw [CapGeometry.frequency,he,highPart,card_image_of_injective _ raised_injective]

lemma parts (p : ℕ) (S : Finset Ix) :
    maskSets p (code S) = lowPart (family p Sᶜ) ∪ highPart (rim (family p S)) := by
  have ha : maskPart p (code S) = family p S := by
    unfold maskPart family
    congr 1
    ext a
    simp [test_code]
  have hb : maskRest p (code S) = family p Sᶜ := by
    unfold maskRest family
    congr 1
    ext a
    simp [test_code]
  rw [maskSets,ha,hb]
  rfl

lemma At.frequency (g : At p x i S) (j : Fin 9) :
    get 32 (freq (fields p) x (code ({j} : Atom))) i =
      CapGeometry.frequency (maskSets p (code S)) j.castSucc := by
  rw [get_freq,g.survive,g.on_rim,← low_frequency,← high_frequency,parts]
  unfold CapGeometry.frequency
  rw [filter_union]
  symm
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro T hl hh
  exact low_absent (mem_filter.mp hl).1 (high_present (mem_filter.mp hh).1)
end RankCompetition.NR01.Odd.Ten.Fast

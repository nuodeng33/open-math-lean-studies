module

public import TerminalTests.Ready

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
variable {r h m u n a d : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ w c b : ℝ}
open scoped Pointwise

def castSet (A : Finset ℕ) : Finset ℤ := A.image fun j : ℕ => (j:ℤ)

lemma cast_card (A : Finset ℕ) : (castSet A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => Int.ofNat_inj.mp h)

lemma sum_bound (A D : Finset ℕ) :
    (castSet A + castSet D).card ≤ (CutRanks.sums A D).card := by
  rw [←cast_card (CutRanks.sums A D)]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨i+j,(CutRanks.sum_mem_iff _).mpr ⟨i,hi,j,hj,rfl⟩,by simp⟩

def Expands (A : Finset ℕ) :=
  ∀ D : Finset ℕ, A.card ≤ D.card → A.card^2 ≤ 17*(CutRanks.sums A D).card

omit [Fintype Ω] [Nonempty Ω] in
theorem grows {ω : Ω} {A : Finset ℕ} (sub : A ⊆ above d (X ω))
    (clean : ¬Packing.Repeated (above d (X ω)) (h^2))
    (good : ¬failure h (integer X ω)) (big : 2048*h^4*(3*h^2) ≤ A.card) : Expands A := by
  intro D size
  obtain ⟨T,inc,eq⟩ := exists_subset_card_eq size
  have mult : Packing.Multiplicity A (3*h^2) :=
    Packing.controlled (fun bad => clean (bad.mono sub))
  have vals : (castSet A : Set ℤ) ⊆ Set.range (integer X ω) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
    exact ⟨i,rfl⟩
  have grow : A.card^2 ≤ 17*(castSet A + castSet T).card := by
    by_contra! fail
    exact good ⟨castSet A,castSet T,3*h^2,vals,by rw [cast_card,cast_card,eq],
      WitnessRows.natural mult,by rw [cast_card,eq];exact big,by rwa [cast_card,eq]⟩
  refine grow.trans (Nat.mul_le_mul_left _ ((sum_bound _ _).trans (card_le_card ?_)))
  intro z hz
  obtain ⟨i,hi,j,hj,rfl⟩ := (CutRanks.sum_mem_iff z).mp hz
  exact (CutRanks.sum_mem_iff _).mpr ⟨i,hi,j,inc hj,rfl⟩

end
end MultiplicationBudget.TerminalTests

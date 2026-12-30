import KSFinalOddLengths

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)


variable [DecidableEq I] [Fintype I]

/-- Any Lie kernel stable under the spin action which misses a single
    infinitesimal rotation intersects the skew words trivially. -/
theorem rigidity (hn : Fintype.card I % 2=1)
    {Q : Submodule ℚ A} (hq : stable F Q) (hl : lieClosed Q)
    (hm : ∃ i k, i≠k ∧ F.E i * F.E k∉Q) :
    ∀ x∈skew F, x∈Q → x=0 := by
  intro x hx h
  by_contra he
  obtain ⟨s,hs,hsq,_⟩ := extract F hn (P:=fun k => k%4=2)
    (fun _ _ => by omega) hq hx h (show x∉(⊥ : Submodule ℚ A) by simpa using he)
  have hc := Finset.card_le_univ s
  have hu := fill F hq (s:=s) (by omega) hsq
  have hb := (level_two F Q).mp (length_two F hn hq hl (by omega) (by omega) hc hu)
  obtain ⟨i,k,hik,hh⟩ := hm
  exact hh (hb i k hik)

omit [Fintype I] in
theorem rotations_in (Q : Submodule ℚ A) :
    two F ≤ Q ↔ ∀ i k, i≠k → F.E i * F.E k∈Q := by
  rw [← level_two]
  exact ⟨fun h s hs => h (in_words F s hs),fun h => words_le F h⟩

omit [Fintype I] [DecidableEq I] in
theorem stable_of_pairs {Q : Submodule ℚ A} (hl : lieClosed Q)
    (hp : ∀ i k, i≠k → F.E i * F.E k∈Q) : stable F Q :=
  fun i k h => hl _ (hp i k h)

/-- In rank one modulo four the spin action has no intermediate Lie
    algebra inside the skew part of the even Clifford word algebra. -/
theorem maximal (hn : Fintype.card I % 4=1)
    {Q : Submodule ℚ A} (hl : lieClosed Q)
    (hp : ∀ i k, i≠k → F.E i * F.E k∈Q) :
    skew F ⊓ Q = two F ∨ skew F ≤ Q := by
  have hq := stable_of_pairs F hl hp
  by_cases hz : skew F ⊓ Q ≤ two F
  · exact Or.inl (le_antisymm hz (le_inf (two_le F) ((rotations_in F Q).mpr hp)))
  right
  obtain ⟨x,hx,hr⟩ := Set.not_subset.mp hz
  obtain ⟨s,hs,hsq,hst⟩ := extract F (by omega) (P:=fun k => k%4=2)
    (fun _ _ => by omega) hq hx.1 hx.2 hr
  have hne : s.card≠2 := fun h => hst (in_words F s h)
  have hu := fill F hq (s:=s) (by omega) hsq
  have h6 := length_six F hn hq hl hs (by omega) (Finset.card_le_univ s) hu
  exact induct_six F hn hq hl ((level_two F Q).mpr hp) h6

theorem injective_on_skew {T : Type*} [AddCommGroup T] [Module ℚ T]
    (D : A →ₗ[ℚ] T) (hn : Fintype.card I % 2=1)
    (hq : stable F (LinearMap.ker D)) (hl : lieClosed (LinearMap.ker D))
    (hm : ∃ i k, i≠k ∧ D (F.E i * F.E k)≠0) :
    Function.Injective (D.domRestrict (skew F)) := by
  intro x y he
  have h : D x.val=D y.val := he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact rigidity F hn hq hl hm _ ((skew F).sub_mem x.property y.property)
    (LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self]))

end OddLie
end
end KSFinal

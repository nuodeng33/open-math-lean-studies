import SectorTag
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical
open Finset
namespace Sector

variable {n : ℕ} {U : Type} {S : U → Set (Fin n)} {phase fee : U → ℕ}

def price {n : ℕ} (a : Fin n) : ℕ :=
  if a.val+7 < n then 2*p n else p n

def feasible (S : U → Set (Fin n)) (fee : U → ℕ)
    (A : Finset (Fin n)) (j B M : ℕ) : Prop :=
  ∃ T : Finset U, T.card ≤ j ∧ (∑ u ∈ T, fee u) ≤ B ∧ (∀ u ∈ T, fee u ≤ M) ∧
    ∀ a ∈ A, ∃ u ∈ T, a ∈ S u

theorem inject (hn : n=8 ∨ n=9) (h : compatible S phase)
    {A : Finset (Fin n)} {f : Fin n → U} (hf : ∀ a ∈ A, a ∈ S (f a)) :
    Set.InjOn f ↑A := by
  intro a ha b hb e
  apply excludes hn h (hf a ha)
  rw [e]
  exact hf b hb

theorem agenda [Nonempty U] (hn : n=8 ∨ n=9) (h : compatible S phase)
    (lo : ∀ u, ∀ a ∈ S u, price a ≤ fee u)
    (hi : ∀ a, ∃ u, a ∈ S u ∧ fee u = price a)
    (A : Finset (Fin n)) (j B M : ℕ) :
    feasible S fee A j B M ↔ A.card ≤ j ∧ (∑ a ∈ A, price a) ≤ B ∧
      ∀ a ∈ A, price a ≤ M := by
  constructor
  · rintro ⟨T,w,b,m,e⟩
    choose! f hf ha using e
    have z := inject hn h ha
    have s : A.image f ⊆ T := by
      intro u hu
      obtain ⟨a,aa,rfl⟩ := mem_image.mp hu
      exact hf a aa
    have k : (∑ a ∈ A, price a) ≤ ∑ u ∈ A.image f, fee u := by
      rw [sum_image z]
      exact sum_le_sum fun a aa => lo _ _ (ha a aa)
    exact ⟨(card_image_of_injOn z) ▸ (card_le_card s).trans w,
      k.trans ((sum_le_sum_of_subset s).trans b),
      fun a aa => (lo _ _ (ha a aa)).trans (m _ (hf a aa))⟩
  · rintro ⟨w,b,m⟩
    choose f hf hz using hi
    have z := inject (A:=A) (f:=f) hn h fun a _ => hf a
    refine ⟨A.image f,card_image_le.trans w,?_,?_,fun a aa =>
      ⟨f a,mem_image_of_mem _ aa,hf a⟩⟩
    · rw [sum_image z]
      simpa only [hz] using b
    · intro u hu
      obtain ⟨a,aa,rfl⟩ := mem_image.mp hu
      rw [hz]
      exact m a aa

end Sector

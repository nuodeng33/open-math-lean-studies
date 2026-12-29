import TurnBook
import EndsTable

open Finset SpectralMenu
open scoped Classical
noncomputable section
namespace EndCosts
variable {ι α δ Γ : Type} [Fintype α] [Fintype δ] {L : ℕ}
    (v : α → Row ι) (A : Γ → Finset ι) (R : Fin L → Finset ι)

def represents : Prop := ∀ I, (∃ x, I ⊆ A x) ↔ Good v I

def response (x : Γ) (i : Fin L) := R i ⊆ A x

theorem tight [DecidableEq ι] (hL : 0 < L) (hA : represents v A)
    (h1 : ∀ i, Good v (R i))
    (h2 : ∀ i j, Good v (R i ∪ R j) → i = j) (j : ℕ) :
    Covers (response A R) j ↔ L ≤ j := by
  constructor
  · rintro ⟨T,_,ht,hT⟩
    choose g hg hs using hT
    have hgi : Function.Injective g := by
      intro i k he
      apply h2
      apply (hA _).mp
      exact ⟨g k,union_subset (he ▸ hs i : R i ⊆ A (g k)) (hs k)⟩
    have hn : univ.image g ⊆ T := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hg i
    have := (card_le_card hn).trans ht
    rwa [card_image_of_injective _ hgi,card_univ,Fintype.card_fin] at this
  · intro hj
    choose g hg using fun i => (hA (R i)).mpr (h1 i)
    refine ⟨univ.image g,?_,?_,?_⟩
    · exact ⟨_,mem_image_of_mem g (mem_univ (⟨0,hL⟩ : Fin L))⟩
    · exact card_image_le.trans (by simpa using hj)
    · exact fun i => ⟨_,mem_image_of_mem g (mem_univ i),hg i⟩

def faces (v : α → Row ι) := {I : Finset ι // Good v I}

def read (v : α → Row ι) : faces v → Finset ι := fun x => x.val

theorem real (v : α → Row ι) : represents v (read v) := by
  intro I
  constructor
  · rintro ⟨x,hx⟩
    exact restrict_good x.property hx
  · exact fun h => ⟨⟨I,h⟩,Subset.rfl⟩

/-- Exact costs transfer to any parameter space with the same attainable
joint supports and closed single-request incidences. -/
theorem transfer [DecidableEq ι] [TopologicalSpace Γ] [Nonempty Γ]
    (hL : 0 < L) (hA : represents v A)
    (hc : ∀ i, IsClosed {x | response A R x i})
    (h1 : ∀ i, Good v (R i))
    (h2 : ∀ i j, Good v (R i ∪ R j) → i = j)
    {j : ℕ} (hj : 0 < j) :
    Intrinsic (response A R) j (if L ≤ j then 0 else 1) :=
  intrinsic_of_iff _ hL hj hc (tight v A R hL hA h1 h2 j)

theorem construct [DecidableEq ι] (F : δ → Finset ι) (h₂ : ∀ b, 2 ≤ #(F b))
    (hf : ∀ a b, F a ⊆ F b → a = b)
    (hL : 0 < L) (h1 : ∀ i, avoids F (R i))
    (h2 : ∀ i j, avoids F (R i ∪ R j) → i = j) :
    ∃ w : Table F → Row ι, (∀ i, ∑ t, w t i = 0) ∧
      (∀ I, Good w I ↔ avoids F I) ∧
      ∀ (B : Type) [TopologicalSpace B] [Nonempty B] (D : B → Finset ι),
       represents w D → (∀ i, IsClosed {x | response D R x i}) →
       ∀ j : ℕ, 0 < j → Intrinsic (response D R) j (if L ≤ j then 0 else 1) := by
  obtain ⟨w,hw,hc,_⟩ := realization F h₂ hf
  refine ⟨w,hw,hc,?_⟩
  intro B _ _ D hd hz j hj
  exact transfer w D R hL hd hz (fun i => (hc _).mpr (h1 i))
    (fun i k h => h2 i k ((hc _).mp h)) hj

end EndCosts
end
module

public import LogRank.SpreadInformation

/-! Finite submodularity and conditional subadditivity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem given_le (p : Law A) (J : A → C) (F : A → B) :
    given p J F ≤ info p J := by
  rw [← conditional]
  have h := mix_ge (law p F) (fun b => law (fiber p F b) J)
  rw [← law_mix,reassemble] at h
  exact h

theorem joint_le (p : Law A) (F : A → B) (J : A → C) :
    joint p F J ≤ info p F + info p J := by
  exact sub_le_iff_le_add'.mp (given_le p J F)

theorem given_subadd (p : Law A) (F : A → B) (J : A → C) (K : A → D) :
    given p (fun a => (J a,K a)) F ≤ given p J F + given p K F := by
  rw [← conditional,← conditional,← conditional,← E_add]
  exact E_le fun _ _ => joint_le _ _ _

theorem condition_more (p : Law A) {F : A → B} {J : A → C} (K : A → D)
    (h : ∀ a b, J a = J b → F a = F b) : given p K J ≤ given p K F := by
  have he := given_subadd p F J K
  have h₁ : joint p F J = info p J := by
    apply info_same
    intro a b
    simp only [Prod.mk.injEq]
    exact ⟨And.right,fun g => ⟨h a b g,g⟩⟩
  have h₂ : joint p F (fun a => (J a,K a)) = joint p J K := by
    apply info_same
    intro a b
    simp only [Prod.mk.injEq]
    exact ⟨And.right,fun g => ⟨h a b g.1,g⟩⟩
  unfold given at he ⊢
  rw [h₁,h₂] at he
  linarith only [he]

theorem submodular (p : Law A) (F : A → B) (J : A → C) (K : A → D) :
    info p F + joint p F (fun a => (J a,K a)) ≤ joint p F J + joint p F K := by
  have he := given_subadd p F J K
  unfold given at he
  linarith only [he]

theorem given_recover (p : Law A) (F : A → B) (J : A → C) (K : A → D)
    (h : ∀ a b, F a = F b → (J a = J b ↔ K a = K b)) :
    given p J F = given p K F := by
  have he : joint p F J = joint p F K := by
    apply info_same
    intro a b
    simp only [Prod.mk.injEq]
    exact and_congr_right (h a b)
  rw [given,given,he]

end LogRank.Spread

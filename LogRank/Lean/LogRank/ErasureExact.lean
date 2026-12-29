module

public import LogRank.ErasureReadout

/-! After arbitrary changes on the erased cells, the optimal menu error is exactly one half. This remains an observed gap up to the perturbation cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open StructureCompetition RealMenu

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T B' : Finset Y}

theorem Core.no_menu (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^a*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h₁ : a+1 ≤ c) (h₂ : q+(4*b+(z+height s*d)) ≤ c)
    (E : Matrix ↥A' ↥B' ℝ) (he : s*nnz E ≤ b*(A'.card*B'.card)) :
    ¬ Menu (block f A' B') E d z :=
  fun hm => hc.few_impossible hs ht hx hy h₁ h₂ he (Menu.few hm s)

def Maximal (f : X → Y → Bool) (d j : ℕ) :=
  freeMenuError f d j = 1/2 ∧
  W_inf (freeStrategy Y d) (targets f) = 0 ∧
  Gamma (freeStrategy Y d) (targets f) = 1/2 ∧
  ∀ {I : Type} [Nonempty I] {S : I → Set (Y → ℝ)} {K : Set (Y → ℝ)} {η δ : ℝ},
    Volume.Observation f d S K η δ → 1/2-2*(η+δ) ≤ W S K j-W_inf S K

theorem equality_of_forbidden {E : Matrix X Y ℝ} {g : X → Y → Bool}
    (hf : ¬ Menu f E d z) (he : ∀ x y, E x y = 0 → f x y = g x y)
    (hd : 0 < d) (hj : 0 < j) (hz : j ≤ 2^z) :
    freeMenuError (Function.swap g) d j = 1/2 :=
  le_antisymm (midpoint _ hd hj) (le_of_not_gt (fun h => hf (readout he hj hz h)))

theorem maximal_of_forbidden {E : Matrix X Y ℝ} {g : X → Y → Bool}
    (hf : ¬ Menu f E d z) (he : ∀ x y, E x y = 0 → f x y = g x y)
    (hd : 0 < d) (hj : 0 < j) (hz : j ≤ 2^z) :
    Maximal (Function.swap g) d j := by
  have hm := equality_of_forbidden hf he hd hj hz
  have hi := freeMenu_adaptive (Function.swap g) hd
  refine ⟨hm,hi,?_,?_⟩
  · change freeMenuError (Function.swap g) d 1 - _ = 1/2
    rw [hi,sub_zero]
    exact equality_of_forbidden hf he hd (by decide) (Nat.two_pow_pos _)
  intro I _ Z K η δ ho
  obtain ⟨h₁,h₂⟩ := ho.bounds hd hj
  rw [hm] at h₁
  linarith only [h₁,h₂]

end LogRank.Erasure

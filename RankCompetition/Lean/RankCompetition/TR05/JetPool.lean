module

public import RankCompetition.TR05.JetInitial

/-!
Enlarge one block of a joint coefficient space, freezing every other block.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q I : Type} [DecidableEq K] (H : Chart K Q) (q l : I → ℕ)
    (p : I → K → ℝ[X]) (i : I)

def pool := ⨆ j, window H ⊥ (q j) (l j) (p j)

def others := ⨆ j, ⨆ _ : j ≠ i, window H ⊥ (q j) (l j) (p j)

theorem pool_in : window H ⊥ (q i) (l i) (p i) ≤ pool H q l p :=
  le_iSup (fun j => window H ⊥ (q j) (l j) (p j)) i

theorem pool_replace (l' : I → ℕ) (p' : I → K → ℝ[X])
    (he : ∀ j, j ≠ i → l' j = l j) (hf : ∀ j, j ≠ i → p' j = p j) :
    pool H q l' p' = window H (others H q l p i) (q i) (l' i) (p' i) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    by_cases h : j = i
    · subst j
      exact window_le _ _ _ _ _ bot_le (fun _ hj => window_base _ _ _ _ _ hj)
        (fun k _ hj => window_angle _ _ _ _ _ k hj)
    rw [he j h,hf j h]
    refine le_trans ?_ (old_window ..)
    exact le_iSup₂_of_le j h le_rfl
  refine window_le _ _ _ _ _ ?_ ?_ ?_
  · refine iSup₂_le fun j hj => ?_
    rw [← he j hj,← hf j hj]
    exact pool_in ..
  · exact fun _ h => pool_in H q l' p' i (window_base _ _ _ _ _ h)
  exact fun k _ h => pool_in H q l' p' i (window_angle _ _ _ _ _ k h)

theorem pool_one [Fintype K] [Fintype Q] {d : ℕ} (hq : 2*q i ≤ l i)
    (hd : d < Fintype.card Q) (hp : d ≤ finrank ℝ (pool H q l p))
    {l' : I → ℕ} (hi : l' i = l i + 1) (he : ∀ j, j ≠ i → l' j = l j) :
    ∃ f, d + 1 ≤ finrank ℝ (pool H q l' f) := by
  rw [pool_replace H q l p i l p (fun _ _ => rfl) (fun _ _ => rfl)] at hp
  obtain ⟨f,hf⟩ := gain_one H _ hq hd (p i) hp
  refine ⟨Function.update p i f,?_⟩
  rw [pool_replace H q l p i _ _ he (fun _ hj => Function.update_of_ne hj _ _),
    hi,Function.update_self]
  exact hf

end RankCompetition.TR05.Jet

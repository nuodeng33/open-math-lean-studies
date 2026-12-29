module

public import LogRank.FibreMessage

/-! The good coordinate and its exception suffice to evaluate an arbitrary successful shift on a whole strip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {K : Type} {x₀ : X} {l : Z → X} {t : B → B}
  {P : ∀ j : Fin s, Plan (fun u z => g (j,u) z) a}

def skip (P : ∀ j : Fin s, Plan (fun u z => g (j,u) z) a) (x₀ : X) (l : Z → X)
    (z : B) (j : Fin s) := (P j).exclude x₀ l z

def route (P : ∀ j : Fin s, Plan (fun u z => g (j,u) z) a) (x₀ : X) (l : Z → X)
    (e : Query s q Y → B) (t : B → B) (m : Fin s × Fin q × Fin q) (y : Y) :=
  let j := m.1
  let i := m.2.1
  let b := m.2.2
  (i ∉ (P j).still b ∧ Good ((P j).palette x₀ l b) i) ∧ Located e t (P j) i b y

theorem route_of_use {y : Y} (hu : useful (skip P x₀ l) e t y) :
    ∃ m, route P x₀ l e t m y := by
  obtain ⟨w,j,hj⟩ := hu
  exact ⟨(j,w j,(P j).extra (t (e (w,y)))),Plan.selected hj rfl,w,rfl,rfl⟩

theorem routing [Fintype Z] [Fintype K] (he : Includes f g e)
    (hc : Computes (Translates.change t g) c) (hl : Fintype.card Z ≤ 2^r)
    (y : K → Y) (hh : ∀ k, useful (skip P x₀ l) e t (y k)) :
    Computes (fun z k => f (l z) (y k)) (indexCost s q+(1+height r+(c+1))) := by
  apply by_message (fun m k => route P x₀ l e t m (y k))
    (fun k => route_of_use (hh k)) (index_bits s q)
  intro m A ha h
  obtain ⟨k,hk⟩ := ha
  have hf := (h k hk).1
  exact rows he hc hl hf.1 hf.2 (fun k : A => y k.val) (fun k => (h _ k.property).2)

end LogRank.Fibre

module

public import LogRank.AxisPartition

/-! One axis per column suffices. The selected output flip has a small ordinary real rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {x₀ : X} {R : Matrix (Input s q X) B ℝ}
variable [Fintype B]
variable [Fintype X] [Fintype Y] {t : B → B}
variable {u : Y → Fin s × Fin q} {z : Y → B}

open BlockLift

def mask (g : Input s q X → B → Bool) (x₀ : X) (u : Y → Fin s × Fin q)
    (z : Y → B) (x : X) (y : Y) := g (feed x₀ (u y).1 (u y).2 x) (z y)

theorem Split.mask_rank (h : Split g x₀ a R)
    (hv : ∀ y, (u y).2 ∉ marked x₀ g a R (z y) (u y).1) :
    (commMatrix (mask g x₀ u z)).rank ≤ s*q*target a := by
  rw [show s*q = Fintype.card (Fin s × Fin q) by simp]
  apply by_label _ u
  intro j
  let Y' := {y // u y = j}
  have he (y : Y') : u y.val = j := y.property
  have hn (y : Y') : j.2 ∉ marked x₀ g a R (z y.val) j.1 := by
    simpa only [he y] using hv y.val
  simp only [mask,show ∀ y : {y // u y = j}, u y.val = j from he]
  exact h.quiet (fun y : Y' => z y.val) j.1 j.2 hn

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem select_axis (he : Includes f g e) (hu : ∀ y, hit x₀ a g R e t y) :
    ∃ (u : Y → Fin s × Fin q) (z : Y → B),
      (∀ y, (u y).2 ∉ marked x₀ g a R (t (z y)) (u y).1) ∧
      ∀ x y, g (feed x₀ (u y).1 (u y).2 x) (z y) = f x y := by
  unfold hit at hu
  choose w j hj using hu
  refine ⟨fun y => (j y,w y (j y)),fun y => e (w y,y),hj,fun x y => ?_⟩
  rw [he]
  simp [bundle,feed,line]

theorem panels (he : Includes f g e) (h : Split g x₀ a R)
    (hu : ∀ y, hit x₀ a g R e t y) {v : Bool}
    (hp : Panels.Family (Translates.change t g) v d k) :
    ∃ H : X → Y → Bool, (commMatrix H).rank ≤ s*q*target a ∧
      Panels.Family (changeBy f H) v (s*q*d) k := by
  obtain ⟨u,z,hz,hf⟩ := select_axis he hu
  refine ⟨mask g x₀ u (t ∘ z),h.mask_rank hz,?_⟩
  rw [show s*q = Fintype.card (Fin s × Fin q) by simp]
  apply routed hp (fun i => feed x₀ i.1 i.2) z u
  intro x y
  unfold Translates.change
  rw [hf]
  rfl

end LogRank.Axis

module

public import RankCompetition.TR05.JetTerminalThreeRow

/-!
Choose three balanced row sizes at the integer rank. Each row uses its cyclic
successor first and the other row last. A zero excess uses only radial columns there.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.TR05.Jet.Terminal

namespace Three

def step : Equiv.Perm (Fin 3) := Circuit.EqualRows.rotation 3 1 (by decide)

theorem step_cases (i : Fin 3) :
    (step i).val = i.val+1 ∨ (step i).val+3 = i.val+1 :=
  Circuit.EqualRows.rotate_cases (by decide : 1 < 3) i

def cycle (r : ℕ) : Cycle (Fin 3) where
  n i := (r+i.val)/3
  f := step
  distinct := Circuit.EqualRows.rotate_ne (by decide) (by decide)
  complete i j := by
    have h₁ := step_cases i
    have h₂ := step_cases (step i)
    omega

theorem skip (i : Fin 3) : step (step i) ≠ i := by
  have h₁ := step_cases i
  have h₂ := step_cases (step i)
  omega

theorem loop (i : Fin 3) : step (step (step i)) = i := by
  have h₁ := step_cases i
  have h₂ := step_cases (step i)
  have h₃ := step_cases (step (step i))
  omega

theorem count (r : ℕ) : ∑ i, (cycle r).n i = r := by
  have he : (univ : Finset (Fin 3)) = {0,1,2} := by
    ext i
    simp
    omega
  rw [he]
  simp [cycle]
  omega

theorem balanced (r : ℕ) (i : Fin 3) :
    Balanced r ((cycle r).n i) ((cycle r).n (step i)) ((cycle r).n (step (step i))) := by
  have h₁ := step_cases i
  have h₂ := step_cases (step i)
  dsimp only [Balanced,cycle]
  omega

theorem valid {a b r H d : ℕ} (G : Budget a b r H d) : (cycle r).Valid a b r := by
  have h := fun i => G.row (balanced r i)
  have hr : 3 < r := by
    have := G.left
    have := G.half
    omega
  exact ⟨Fintype.card_fin _, count r, hr, fun i => (h i).pos, fun i => (h i).small,
    fun i => (h i).lower, fun i => (h i).upper, fun i => (h i).plain, fun i => (h i).moved,
    skip, loop⟩

end Three

theorem three (a b : ℕ) (ha : 3 ≤ a) (hb : a+2 ≤ b) (hr : b < 3*a*b/(a+b+1)) :
    ∃ D : Cycle (Fin 3), D.Valid a b (3*a*b/(a+b+1)) :=
  ⟨Three.cycle _, Three.valid (Three.budget ha hb hr rfl)⟩

end RankCompetition.TR05.Jet.Terminal

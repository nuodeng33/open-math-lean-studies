module

public import RankCompetition.TR05.JetTerminalFlexFiveGrow

/-!
Three routing permutations and sixteen starting points. The checks are
integer comparisons of the coefficients from the polynomial identities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Five

variable {B C r n j w s m k u l x y a b g : ℕ}

namespace Base

def balanced (r : ℕ) (i : Fin 5) := r/5 + if i.val < r%5 then 1 else 0

def first (r : ℕ) : Board :=
  ⟨balanced r, ![3,2,4,1,0], ![4,3,1,0,2],
    ![{2},{3},{0},{4},{1}]⟩

def second (r : ℕ) : Board :=
  ⟨balanced r, ![3,4,1,2,0], ![4,2,3,0,1],
    ![{1,2},{2,3},{0,4},{0,4},{1,3}]⟩

def alternate : Board :=
  ⟨balanced 32, ![4,0,3,1,2], ![1,3,4,2,0],
    ![{1,2},{2,3},{0,4},{0,4},{1,3}]⟩

theorem a10 : (first 10).Starts 1 4 10 0 := by decide
theorem a21 : (first 21).Starts 1 8 21 13 := by decide
theorem a26 : (first 26).Starts 1 9 26 0 := by decide
theorem a31 : (first 31).Starts 1 10 31 0 := by decide
theorem a22 : (first 22).Starts 1 8 22 0 := by decide
theorem a37 : (first 37).Starts 1 12 37 0 := by decide
theorem a18 : (first 18).Starts 1 6 18 0 := by decide
theorem a14 : (first 14).Starts 1 5 14 0 := by decide

theorem b15 : (second 15).Starts 2 5 15 0 := by decide
theorem b26 : (second 26).Starts 2 8 26 21 := by decide
theorem b31 : (second 31).Starts 2 9 31 0 := by decide
theorem b32 : alternate.Starts 2 10 32 24 := by decide
theorem b27 : (second 27).Starts 2 8 27 0 := by decide
theorem b23 : (second 23).Starts 2 7 23 0 := by decide
theorem b19 : (second 19).Starts 2 6 19 16 := by decide
theorem b34 : (second 34).Starts 2 10 34 0 := by decide

end Base

end Five

end RankCompetition.TR05.Jet.Terminal

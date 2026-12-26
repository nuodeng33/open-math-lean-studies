module

public import RankCompetition.NR01.GaleTree

/-!
The compiler for a static table. A row is computed on demand and shared by its literal index.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

/-- A balanced selector keeps all 32 rows in a common expression. -/
def select (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then if i < 1 then f 0 else f 1 else if i < 3 then f 2 else f 3
      else
        if i < 6 then if i < 5 then f 4 else f 5 else if i < 7 then f 6 else f 7
    else
      if i < 12 then
        if i < 10 then if i < 9 then f 8 else f 9 else if i < 11 then f 10 else f 11
      else
        if i < 14 then if i < 13 then f 12 else f 13 else if i < 15 then f 14 else f 15
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then if i < 17 then f 16 else f 17 else if i < 19 then f 18 else f 19
      else
        if i < 22 then if i < 21 then f 20 else f 21 else if i < 23 then f 22 else f 23
    else
      if i < 28 then
        if i < 26 then if i < 25 then f 24 else f 25 else if i < 27 then f 26 else f 27
      else
        if i < 30 then if i < 29 then f 28 else f 29 else if i < 31 then f 30 else f 31

theorem select_eval (f : ℕ → ℕ) (i : ℕ) (hi : i < 32) : select f i = f i := by
  interval_cases i <;> rfl

def build (e : Table) : Engine := ⟨e,select (grid e)⟩

theorem build_ok (e : Table) : (build e).Sound := by
  intro i hi
  change select (grid e) i = matrix e i
  rw [select_eval _ i hi,grid_eq]

end RankCompetition.NR01.Gale

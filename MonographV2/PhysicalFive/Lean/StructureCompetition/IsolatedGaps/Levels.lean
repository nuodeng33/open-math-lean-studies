module

public import StructureCompetition.PencilSelection.WeakDrops
public import Mathlib.Tactic

/-! Three budgets, their genuine old register spaces and the full unrestricted prefix. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

inductive Level where
  | six
  | seven
  | eight
  deriving DecidableEq, Fintype

namespace Level

def k : Level → ℕ
  | six => 3
  | seven => 4
  | eight => 5

def budget (l : Level) := l.k+3
def height (l : Level) := 3*l.k-1
def degree (l : Level) := 4*l.height

theorem degree_formula (l : Level) : l.degree = 12*l.k-4 := by cases l <;> rfl
theorem k_pos (l : Level) : 0 < l.k := by cases l <;> decide
theorem height_pos (l : Level) : 0 < l.height := by cases l <;> decide
theorem degree_pos (l : Level) : 32 ≤ l.degree := by cases l <;> decide

end Level

def twenty (P : Prefix) := P.T * P.H
def square (P : Prefix) := P.T * P.T
def fortyFour (P : Prefix) := square P * twenty P

def old (P : Prefix) : Level → Reg
  | .six => augment P.V (twenty P)
  | .seven => augment (augment P.V (twenty P)) (square P)
  | .eight => augment (augment (augment P.V (twenty P)) (square P)) (fortyFour P)

def realProduct (P : Prefix) : Level → ℝ[X]
  | .six => twenty P * P.T
  | .seven => fortyFour P
  | .eight => fortyFour P * P.T

theorem product_eq (P : Prefix) (l : Level) :
    realProduct P l = P.H^l.k * P.L^(l.k-1) := by
  cases l <;> norm_num [realProduct,Level.k,fortyFour,square,twenty,Prefix.T] <;> ring

theorem old_program (P : Prefix) (l : Level) :
    Program initial (l.budget-1) (old P l) := by
  have h5 : Program initial 5 (old P .six) :=
    (program_V P).gate (T_mem P) (U_le_V P (H_mem P))
  have h6 : Program initial 6 (old P .seven) :=
    h5.gate (old_mem (T_mem P)) (old_mem (T_mem P))
  have h7 : Program initial 7 (old P .eight) :=
    h6.gate (new_mem _ _) (old_mem (new_mem _ _))
  cases l
  · exact h5
  · exact h6
  exact h7

lemma old_V (P : Prefix) (l : Level) : P.V ≤ old P l := by
  cases l
  · exact le_sup_left
  · exact le_sup_left.trans le_sup_left
  exact (le_sup_left.trans le_sup_left).trans le_sup_left

theorem unrestricted_program (P : Prefix) (l : Level) :
    Program initial l.budget (augment (old P l) (realProduct P l)) := by
  cases l
  · exact (old_program P .six).gate (new_mem _ _) (old_V _ _ (T_mem _))
  · exact old_program P .eight
  exact (old_program P .eight).gate (new_mem _ _) (old_V _ _ (T_mem _))

theorem parallel_program (P : Prefix) :
    Program initial 6 (augment (augment P.V (square P)) (P.T * (P.T+P.H))) ∧
    augment (augment P.V (square P)) (P.T * (P.T+P.H)) = old P .seven := by
  have ht := T_mem P
  have hh := U_le_V P (H_mem P)
  refine ⟨((program_V P).gate ht ht).gate (old_mem ht) (old_mem (P.V.add_mem ht hh)),?_⟩
  have hs : P.T * (P.T+P.H) - twenty P ∈ augment P.V (square P) := by
    rw [mul_add,twenty,add_sub_cancel_right]
    exact new_mem _ _
  rw [augment_eq hs,old,augment,augment,augment,augment,sup_right_comm]

end

end StructureCompetition.IsolatedGaps

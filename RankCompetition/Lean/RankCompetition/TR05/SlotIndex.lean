module

public import RankCompetition.TR05.Confluent

/-!
Index the two members of every pair and all remaining ordinary
positions by a single prescribed label set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable {P Y I : Type} [Fintype P] [Fintype Y] [DecidableEq P] [Fintype I]
variable (e : P ⊕ P ⊕ Y ≃ I) (C : Chart K Q)

def left (i : P) := e (.inl i)
def right (i : P) := e (.inr (.inl i))
def rest (j : Y) := e (.inr (.inr j))

omit [Fintype P] [Fintype Y] [DecidableEq P] [Fintype I] in
theorem apart (i : P) : left e i ≠ right e i := fun h => by
  have := e.injective h
  contradiction

omit [DecidableEq P] in
theorem rearrange (f : I → (Q → ℝ)) :
    ∑ i, f i = (∑ i : P, (f (left e i) + f (right e i))) +
        ∑ j : Y, f (rest e j) := by
  rw [← e.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,sum_add_distrib,add_assoc]
  rfl

def divided (x : I → Pt K) : Nodes P Y K :=
  (fun i => (x (left e i),x (right e i)-x (left e i)),fun j => x (rest e j))

def combine (w : Weights P Y K) (j : I) : Tang K :=
  Sum.elim (fun i => (w.1 i).1) (Sum.elim (fun i => (w.1 i).2) w.2) (e.symm j)

theorem ordinary_injective (x : I → Pt K)
    (h : ∀ u : I → Tang K, ∑ i, tangent C (x i) (u i) = 0 → u = 0) :
    Function.Injective (columns C ∅ (divided e x)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hu : combine e w = 0 := by
    apply h
    rw [rearrange e]
    rw [columns_apply] at hw
    simpa [left,right,rest,combine,divided,block,splitpair_apply] using hw
  apply Prod.ext
  · funext i
    apply Prod.ext
    · simpa [combine,left] using congrFun hu (left e i)
    simpa [combine,right] using congrFun hu (right e i)
  funext j
  simpa [combine,rest] using congrFun hu (rest e j)

end RankCompetition.TR05.Confluence

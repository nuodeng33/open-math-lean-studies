module

public import Pools.History
public import Pools.Disjoint

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

variable {A J Ω : Type} [LinearOrder J] [Fintype J] [Fintype A] [Nonempty A]
  [Fintype Ω] [Nonempty Ω] {top : Bool} {n r start stop f : ℕ} {fees : ℕ → ℕ}
  {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {g : J → ℕ} {X : Ω → A → ℕ} {b p : ℝ}

def Stage (states : ℕ → Finset ℕ → Prop) (i : ℕ) (X : Ω → A → ℕ) :=
  ∀ ω, Function.Injective (X ω) ∧ Ready states i (X ω)

/-- A whole pool sampled in chronological order. Both the transition
bound and feasibility are inherited by this single ensemble. -/
theorem block (game : Branches n r fees initial states) (end' : stop ≤ n)
    (plan : Schedule fees start stop f g) (before : start ≤ stop)
    (room : Room top (Fintype.card J) f p b) (cap : ∀ ω a, atom (X ω) a ≤ p)
    (src : ∀ ω, Ready states start (X ω)) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Z : T → J → ℕ),
      Layer top b X Z ∧ Stage states stop Z := by
  classical
  have prep : Sample (History top states start stop g X) b univ := by
    apply generate _ (zero_le_one.trans room.cost)
    · exact fun ω _ => empty_history game end' (src ω)
    intro j _ S _ small ω q old
    exact old.transition game end' plan room (cap ω) (Finset.card_le_univ _) j small
  obtain ⟨T,_,_,π,q,h,ctl⟩ := prep
  refine ⟨T,inferInstance,inferInstance,fun t => tally (X (π t)) (q t),
    layer X ctl (fun t => (h t).distinct.all.2),?_⟩
  intro t
  obtain ⟨D,here,_,hold⟩ := (h t).extend _ before le_rfl (fun _ _ => plan.late _)
  exact ⟨(h t).distinct.all.1,D,here,fun j => hold j (mem_univ _)⟩

omit [Nonempty Ω] [Fintype Ω] [Nonempty A] in
lemma Stage.cap (h : Stage states start X) (ω : Ω) (a : ℕ) :
    atom (X ω) a ≤ 1/(Fintype.card A:ℝ) := atomic (h ω).1 a

end
end MultiplicationBudget.Pools

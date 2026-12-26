module

public import TerminalTree.Advance

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

variable {A J Ω : Type} [LinearOrder J] [Fintype J] [Fintype A] [Nonempty A]
  [Fintype Ω] [Nonempty Ω] {n r start stop f : ℕ} {fees : ℕ → ℕ}
  {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {g : J → ℕ} {X : Ω → A → ℕ}

theorem first_block (game : Branches n r fees initial states) (end' : stop ≤ n)
    (plan : Schedule fees start stop f g) (before : start ≤ stop)
    (room : ∀ ω, Start (X ω) f (Fintype.card J))
    (src : ∀ ω, Ready states start (X ω)) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Z : T → J → ℕ),
      Layer false 2 X Z ∧ Stage states stop Z := by
  classical
  have prep : Sample (History false states start stop g X) 2 univ := by
    apply generate _ (by norm_num : (0:ℝ) ≤ 2)
    · exact fun ω _ => empty_history game end' (src ω)
    intro j _ S _ small ω q old
    exact advance_one game end' plan (room ω) old (Finset.card_le_univ _) j small
  obtain ⟨T,_,_,π,q,h,ctl⟩ := prep
  refine ⟨T,inferInstance,inferInstance,fun t => tally (X (π t)) (q t),
    layer X ctl (fun t => (h t).distinct.all.2),?_⟩
  intro t
  obtain ⟨D,here,_,hold⟩ := (h t).extend _ before le_rfl (fun _ _ => plan.late _)
  exact ⟨(h t).distinct.all.1,D,here,fun j => hold j (mem_univ _)⟩

theorem first {m slots : ℕ} {v : ℕ → ℕ} {x : A → ℕ}
    (plan : Timeline fees start stop f slots v) (game : Branches n r fees initial states)
    (end' : stop ≤ n) (le : m ≤ slots) (room : Start x f m)
    (src : ∀ a, x a ∈ initial start) (u : ℕ) (w : ℝ) :
    Viable states x 1 (v m) m u w 2 := by
  have goes := (plan.upper 0).trans end'
  obtain ⟨D,sub,hit⟩ := game.extend _ _ plan.lower goes _ (game.original _ (plan.lower.trans goes))
  have ready : Ready states (v 0) x := ⟨D,hit,fun a => sub (src a)⟩
  have timeline := plan.schedule (by omega : 0+m ≤ slots)
  obtain ⟨T,_,_,Z,lay,done⟩ :=
    first_block (X := fun _ : Unit => x) game ((plan.upper _).trans end') timeline
      (plan.mono (by omega) (by omega)) (fun _ => by simpa using room) (fun _ => ready)
  rw [Nat.zero_add] at done
  exact ⟨T,Bool → A,inferInstance,inferInstance,inferInstance,inferInstance,Z,doubled x,
    done,(Reference.zero x).double,base x lay u w (by norm_num)⟩

end
end MultiplicationBudget.TerminalTree

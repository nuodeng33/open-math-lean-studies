module

public import TerminalTree.Admission

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

open scoped BigOperators
variable {A J Ω : Type} [LinearOrder J] [Fintype A] [Nonempty A]
  {n r start stop f m : ℕ} {fees : ℕ → ℕ}
  {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {g : J → ℕ} {X : Ω → A → ℕ} {S : Finset J} {ω : Ω} {q : J → Bool → A}

lemma advance_one (game : Branches n r fees initial states) (end' : stop ≤ n)
    (plan : Schedule fees start stop f g)
    (room : Start (X ω) f m)
    (old : History false states start stop g X S ω q)
    (size : S.card ≤ m) (j : J) (fresh : ∀ i ∈ S, i < j) :
    ∃ W : Finset (Bool → A), Sufficient _ W 2 ∧
      ∀ a ∈ W, History false states start stop g X (insert j S) ω (Function.update q j a) := by
  classical
  have h := plan.late j
  obtain ⟨D,hit,origin,past⟩ := old.extend (g j) (plan.early _) h.le
    (fun i hi => plan.order (fresh _ hi))
  have offer : ∃ F ⊆ D, D.card-F.card ≤ f ∧ ∀ a ∈ F, ∃ G ⊆ D, D.card-G.card ≤ f ∧
       ∀ c ∈ G, advance states (g j) D (a+c) := by
    obtain ⟨F,sub,ne,choices⟩ := game.choose _ (h.trans_le end') D hit
    have paid := plan.pay j
    obtain ⟨a,ha⟩ := ne
    obtain ⟨_,_,_,eff,_⟩ := choices _ ha
    refine ⟨F,sub,by omega,?_⟩
    intro x hx
    obtain ⟨G,ok,_,eff',yes⟩ := choices _ hx
    exact ⟨G,ok,by omega,yes⟩
  obtain ⟨W,ok,good⟩ := room.accept (V := parents (X ω) q S) origin
    (show (sums (X ω) q S).card ≤ m from card_image_le.trans size)
    _ offer
  refine ⟨W,ok,?_⟩
  intro a ha
  have out := good _ ha
  have hj : j ∉ S := fun hj => lt_irrefl _ (fresh j hj)
  refine ⟨old.distinct.grow hj out,?_⟩
  intro i _ upper later
  obtain ⟨E,sub,now,used⟩ := out.nextStep
  obtain ⟨G,inc,here⟩ := game.extend _ i (later j (mem_insert_self ..)) (upper.trans end') E now
  refine ⟨G,here,fun c => inc (sub (origin c)),?_⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|prev
  · rw [tally,Function.update_self]
    exact inc used
  rw [tally,updated hj prev]
  exact inc (sub (past _ prev))

end
end MultiplicationBudget.TerminalTree

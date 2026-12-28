module

public import Pools.Distinct

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

variable {A J Ω : Type} [LinearOrder J] [Fintype A] [Nonempty A]
  {top : Bool} {n r start stop f m : ℕ} {fees : ℕ → ℕ}
  {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {g : J → ℕ} {X : Ω → A → ℕ} {S : Finset J} {ω : Ω} {q : J → Bool → A} {b p : ℝ}

def Ready (states : ℕ → Finset ℕ → Prop) (i : ℕ) (x : A → ℕ) :=
  ∃ D, states i D ∧ ∀ a, x a ∈ D

structure Schedule (fees : ℕ → ℕ) (start stop f : ℕ) (g : J → ℕ) : Prop where
  early : ∀ i, start ≤ g i
  late : ∀ i, g i < stop
  pay : ∀ i, fees (g i) ≤ f
  order : StrictMono g

structure History (top : Bool) (states : ℕ → Finset ℕ → Prop) (start stop : ℕ) (g : J → ℕ)
    (X : Ω → A → ℕ) (S : Finset J) (ω : Ω) (q : J → Bool → A) : Prop where
  distinct : Distinct top (X ω) q S
  extend : ∀ i, start ≤ i → i ≤ stop → (∀ j ∈ S, g j < i) →
    ∃ D, states i D ∧ (∀ a, X ω a ∈ D) ∧ ∀ j ∈ S, tally (X ω) q j ∈ D

omit [LinearOrder J] [Fintype A] [Nonempty A] in
lemma empty_history (game : Branches n r fees initial states) (end' : stop ≤ n)
    (src : Ready states start (X ω)) : History top states start stop g X ∅ ω q := by
  constructor
  · simp [Distinct]
  intro i lower upper _
  obtain ⟨D,at',hold⟩ := src
  obtain ⟨E,sub,here⟩ := game.extend _ _ lower (upper.trans end') _ at'
  exact ⟨E,here,fun a => sub (hold a),by simp⟩

def advance (states : ℕ → Finset ℕ → Prop) (i : ℕ) (D : Finset ℕ) (z : ℕ) :=
  ∃ E, D ⊆ E ∧ states (i+1) E ∧ z ∈ E

lemma History.transition (game : Branches n r fees initial states) (end' : stop ≤ n)
    (plan : Schedule fees start stop f g)
    (room : Room top m f p b) (cap : ∀ a, atom (X ω) a ≤ p)
    (old : History top states start stop g X S ω q)
    (size : S.card ≤ m) (j : J) (fresh : ∀ i ∈ S, i < j) :
    ∃ W : Finset (Bool → A), Sufficient _ W b ∧
      ∀ a ∈ W, History top states start stop g X (insert j S) ω (Function.update q j a) := by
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
  obtain ⟨W,ok,good⟩ := feasible_pair cap room origin
    (show (sums (X ω) q S).card ≤ m from card_image_le.trans size)
    (parents_card (X ω) q size) _ offer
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
end MultiplicationBudget.Pools

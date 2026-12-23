module

public import Pools.Block

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

open Specialization

structure Timeline (fees : ℕ → ℕ) (start stop f slots : ℕ) (g : ℕ → ℕ) : Prop where
  lower : start ≤ g 0
  upper : ∀ i, g i ≤ stop
  strict : ∀ i j, i < j → j ≤ slots → g i < g j
  charge : ∀ i < slots, fees (g i) ≤ f

variable {start stop f slots i j n r m : ℕ} {fees g : ℕ → ℕ}
  {U : Finset ℕ} {states : ℕ → Finset ℕ → Prop} {initial : ℕ → Finset ℕ}
  {A Ω : Type} {X : Ω → A → ℕ} {p b : ℝ} {top : Bool}

theorem timeline (le : start ≤ stop)
    (h : ∀ j ∈ U, start ≤ j ∧ j < stop ∧ fees j ≤ f) :
    ∃ g, Timeline fees start stop f U.card g := by
  let g := fun i : ℕ => if hi : i < U.card then U.orderEmbOfFin rfl ⟨i,hi⟩ else stop
  have good (i : ℕ) (hi : i < U.card) : start ≤ g i ∧ g i < stop ∧ fees (g i) ≤ f := by
    unfold g
    rw [dite_eq_left hi]
    exact h _ (U.orderEmbOfFin_mem ..)
  refine ⟨g,?_,?_,?_,fun i hi => (good i hi).2.2⟩
  · by_cases nonempty : 0 < U.card
    · exact (good _ nonempty).1
    simpa only [g,dite_eq_right nonempty] using le
  · intro i
    by_cases early : i < U.card
    · exact (good i early).2.1.le
    simp only [g,dite_eq_right early,le_refl]
  intro i j ij bound
  have hi := ij.trans_le bound
  by_cases hj : j < U.card
  · simp only [g,dite_eq_left hi,dite_eq_left hj]
    exact (U.orderEmbOfFin rfl).strictMono ij
  have eq : g j = stop := by simp only [g,dite_eq_right hj]
  rw [eq]
  exact (good _ hi).2.1

lemma Timeline.mono (h : Timeline fees start stop f slots g) (ij : i ≤ j) (le : j ≤ slots) :
    g i ≤ g j := by
  rcases ij.eq_or_lt with eq|lt
  · exact congrArg g eq |>.le
  exact (h.strict i j lt le).le

lemma Timeline.schedule (h : Timeline fees start stop f slots g) (le : i+m ≤ slots) :
    Schedule fees (g i) (g (i+m)) f (fun a : Fin m => g (i+a.val)) := by
  refine ⟨fun a => h.mono (by omega) (by omega),fun a => h.strict _ _ (by omega) le,
    fun a => h.charge _ (by omega),?_⟩
  intro a c ac
  exact h.strict _ _ (by omega) (by omega)

theorem Timeline.block [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    (h : Timeline fees start stop f slots g) (game : Branches n r fees initial states)
    (end' : stop ≤ n) (le : i+m ≤ slots) (room : Room top m f p b)
    (cap : ∀ ω a, atom (X ω) a ≤ p) (src : ∀ ω, Ready states (g i) (X ω)) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (Z : T → Fin m → ℕ),
      Layer top b X Z ∧ Stage states (g (i+m)) Z :=
  Pools.block game ((h.upper _).trans end') (h.schedule le) (h.mono (by omega) le)
    (by simpa using room) cap src

end
end MultiplicationBudget.Pools

module
public import RollingFourier.LocalFlagBridge
public import RollingFourier.ForbiddenPairs

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
noncomputable section

variable {K : Type} [Field K] [CharZero K]

/-- A concrete one-gate plan from the genuine specialized state.
Ordinary step and its charge are chosen first. The two forbidden lists
are fixed by that same selection; the second one depends on the input
pivot but not on later trial events. -/
structure GatePlan (P : Route K) (i : ℕ) (D : Finset ℕ) where
  a : ℕ
  b : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  F : Finset ℕ
  G : ℕ → Finset ℕ
  select : Selection P i D a b z
  budget : p+q ≤ P.loss ⊤ i-charge D a b z
  first_subset : F ⊆ LocalFlags.positive D (threshold a b z)
  first_size : (LocalFlags.positive D (threshold a b z)).card ≤ F.card+p
  second_subset : ∀ x ∈ F, G x ⊆ LocalFlags.positive D (threshold a b z)
  second_size : ∀ x ∈ F, (LocalFlags.positive D (threshold a b z)).card ≤ (G x).card+q
  second_use : ∀ x ∈ F, ∀ y ∈ G x, insert_sum P i D x y

/-- Construct the actual ordinary choice and allowed alternate pairs,
using the accepted original LOCAL-FLAG theorem rather than a new
assumption that the desired gate can be extended. -/
theorem gate_plan_exists {P : Route K} {D : Finset ℕ} {i n bound : ℕ}
    (valid : P.Valid bound n) (hi : i < n) (state : State P i D) :
    Nonempty (GatePlan P i D) := by
  classical
  obtain ⟨a,b,z,h⟩ := LocalFlags.choose valid hi state
  obtain ⟨p,q,hbudget,F,hF,hFsize,hall⟩ := h.positive_pairs
  choose G hG hGsize hGuse using hall
  let G' := fun x => if hx : x ∈ F then G x hx else ∅
  refine ⟨⟨a,b,z,p,q,F,G',h,hbudget,hF,hFsize,?_,?_,?_⟩⟩
  · intro x hx
    simpa [G',hx] using hG x hx
  · intro x hx
    simpa [G',hx] using hGsize x hx
  · intro x hx y hy
    exact hGuse x hx y (by simpa [G',hx] using hy)

/-- A canonical noncomputable gate plan depending only on the prefix
state, original gate index and route validity. No coin or proposal
argument appears, so this can be selected before the trial. -/
def choose_gate_plan {P : Route K} {D : Finset ℕ} {i n bound : ℕ}
    (valid : P.Valid bound n) (hi : i < n) (state : State P i D) : GatePlan P i D :=
  Classical.choice (gate_plan_exists valid hi state)

/-- Actual gate extension for every coin outcome and proposal pair.
The ordinary choice is used on nontrials and forbidden trials; the
sampling action uses the exact alternate pair via insert_sum. Every
transition is an actual specialized state and keeps all prior pivots. -/
theorem gate_plan_step {P : Route K} {i : ℕ} {D : Finset ℕ}
    (g : GatePlan P i D) (trial : Bool) (x y : ℕ) :
    ∃ E, D ⊆ E ∧ State P (i+1) E ∧
      (trial = true ∧ x ∈ g.F ∧ y ∈ g.G x → x+y ∈ E) ∧
      (¬ (trial = true ∧ x ∈ g.F ∧ y ∈ g.G x) → E = insert g.z D) := by
  classical
  by_cases h : trial = true ∧ x ∈ g.F ∧ y ∈ g.G x
  · obtain ⟨E,hE,hs,hxy⟩ := g.second_use x h.2.1 y h.2.2
    exact ⟨E,hE,hs,fun _ => hxy,fun hn => (hn h).elim⟩
  · refine ⟨insert g.z D,subset_insert _ _,g.select.ordinary,?_,fun _ => rfl⟩
    intro ha
    exact (h ha).elim

/-- Actual exclusion cardinalities from the selected ordinary charge. -/
theorem gate_plan_exclusions {P : Route K} {i : ℕ} {D : Finset ℕ}
    (g : GatePlan P i D) :
    ((LocalFlags.positive D (threshold g.a g.b g.z)) \ g.F).card ≤ g.p ∧
      (∀ x ∈ g.F, ((LocalFlags.positive D (threshold g.a g.b g.z)) \ g.G x).card ≤ g.q) ∧
      g.p+g.q ≤ P.loss ⊤ i-charge D g.a g.b g.z := by
  refine ⟨?_,?_,g.budget⟩
  · rw [card_sdiff_of_subset g.first_subset]
    have H := g.first_size
    omega
  · intro x hx
    rw [card_sdiff_of_subset (g.second_subset x hx)]
    have H := g.second_size x hx
    omega

end
end MultiplicationBudget.RollingFourier

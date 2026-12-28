module

public import TerminalTree.Source

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

open scoped BigOperators
variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ} {m f : ℕ} {p : ℝ}

lemma Start.usable (h : Start x f m) {L M : Finset ℕ} (few : L.card ≤ f) (seen : M.card ≤ m)
    {R : A → Finset ℕ} (right : ∀ i, (R i).card ≤ f) (ok : (Bool → A) → Prop)
    (valid : ∀ q, x (q false) ∉ L → x (q true) ∉ R (q false) → newSum x q ∉ M → ok q) :
    ∃ W : Finset (Bool → A), Sufficient _ W 2 ∧ ∀ q ∈ W, ok q := by
  classical
  have low (q : Bool → A) : 1-(bit (x (q false) ∈ L)+bit (x (q true) ∈ R (q false)))-
      bit (newSum x q ∈ M) ≤ if ok q then (1:ℝ) else 0 := by
    have a := bit_nonneg (x (q false) ∈ L)
    have b := bit_nonneg (x (q true) ∈ R (q false))
    have c := bit_nonneg (newSum x q ∈ M)
    split
    · linarith
    next no =>
      by_cases p : x (q false) ∈ L
      · linarith only [b,c,bit_yes p]
      by_cases t : x (q true) ∈ R (q false)
      · linarith only [a,c,bit_yes t]
      by_cases u : newSum x q ∈ M
      · linarith only [a,b,bit_yes u]
      exact (no (valid q p t u)).elim
  have le := avg_mono low
  rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,Fintype.expect_const] at le
  have cost : 1 ≤ 2*(𝔼 q, if ok q then (1:ℝ) else 0) := by
    linarith only [le,split L few h.concentration R right,h.pairs M seen]
  refine ⟨univ.filter ok,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,←mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul] at cost
  exact cost

theorem Start.accept (h : Start x f m) {D M V : Finset ℕ}
    (origin : ∀ i, x i ∈ D) (seen : M.card ≤ m) (next : ℕ → Prop)
    (pick : ∃ F ⊆ D, D.card-F.card ≤ f ∧ ∀ a ∈ F, ∃ G ⊆ D, D.card-G.card ≤ f ∧
       ∀ c ∈ G, next (a+c)) :
    ∃ W : Finset (Bool → A), Sufficient _ W 2 ∧ ∀ q ∈ W, Accepted false x M V next q := by
  obtain ⟨F,sub,few,one⟩ := pick
  have choose (i : A) : ∃ R : Finset ℕ, R.card ≤ f ∧
      (x i ∈ F → ∀ j, x j ∉ R → next (x i+x j)) := by
    by_cases mem : x i ∈ F
    · obtain ⟨G,inc,bound,works⟩ := one _ mem
      refine ⟨D \ G,by rwa [card_sdiff_of_subset inc],fun _ j no => works _
        (by_contra fun out => no (mem_sdiff.mpr ⟨origin j,out⟩))⟩
    exact ⟨∅,by simp,fun a => (mem a).elim⟩
  choose R size works using choose
  apply h.usable (L := D \ F) (by rwa [card_sdiff_of_subset sub]) seen size
  intro q left right good
  have yes : x (q false) ∈ F := by_contra fun no => left (mem_sdiff.mpr ⟨origin _,no⟩)
  exact ⟨good,by simp,by simp,works _ yes _ right⟩

end
end MultiplicationBudget.TerminalTree

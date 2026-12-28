module

public import Pools.Pair

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {A : Type} [Fintype A] [Nonempty A] {x : A → ℕ}
  {p b : ℝ} {n f : ℕ} {top : Bool} {D M V : Finset ℕ}

def extra (top : Bool) (n : ℕ) := if top then 2*n else 0

def reject (top : Bool) (n f : ℕ) := f+extra top n+(f+extra top n+n+if top then 1 else 0)

structure Room (top : Bool) (n f : ℕ) (p b : ℝ) : Prop where
  pos : 0 ≤ p
  cost : 1 ≤ b
  space : 1 ≤ b*(1-(reject top n f:ℝ)*p)

def newSum (x : A → ℕ) (q : Bool → A) := x (q false) + x (q true)

structure Accepted (top : Bool) (x : A → ℕ) (M V : Finset ℕ)
    (next : ℕ → Prop) (q : Bool → A) : Prop where
  new : newSum x q ∉ M
  unused : top = true → ∀ k, x (q k) ∉ V
  distinct : top = true → x (q false) ≠ x (q true)
  nextStep : next (newSum x q)

def avoid (top : Bool) (V : Finset ℕ) := if top then V else ∅

lemma skip_card (top : Bool) (le : V.card ≤ 2*n) : (avoid top V).card ≤ extra top n := by
  cases top <;> simp [avoid,extra,le]

lemma skip_card_one (top : Bool) (a : ℕ) :
    (avoid top {a}).card ≤ (if top then 1 else 0) := by cases top <;>simp [avoid]

lemma skipped {a : ℕ} (h : a ∉ avoid top V) (ht : top = true) : a ∉ V := by
  simpa [avoid,ht] using h

theorem feasible_pair (cap : ∀ a, atom x a ≤ p) (room : Room top n f p b)
    (src : ∀ i, x i ∈ D) (used : M.card ≤ n) (seen : V.card ≤ 2*n)
    (next : ℕ → Prop)
    (pick : ∃ F ⊆ D, D.card-F.card ≤ f ∧ ∀ a ∈ F, ∃ G ⊆ D, D.card-G.card ≤ f ∧
       ∀ c ∈ G, next (a+c)) :
    ∃ W : Finset (Bool → A), Sufficient _ W b ∧ ∀ q ∈ W, Accepted top x M V next q := by
  obtain ⟨F,sub,few,one⟩ := pick
  have le : ((D \ F) ∪ avoid top V).card ≤ f+extra top n := by
    apply (Finset.card_union_le ..).trans
    rw [card_sdiff_of_subset sub]
    exact Nat.add_le_add few (skip_card top seen)
  let u := f+extra top n+n+if top then 1 else 0
  apply sufficient_pairs (u := u) cap room.pos _ _ le _ (zero_le_one.trans room.cost)
  · simpa only [reject,u,Nat.cast_add] using room.space
  intro i hi
  have h := not_or.mp (mt Finset.mem_union.mpr hi)
  have good : x i ∈ F := by
    by_contra no
    exact h.1 (mem_sdiff.mpr ⟨src _,no⟩)
  obtain ⟨G,gsub,little,two⟩ := one _ good
  let R := M.image (fun z => z - x i)
  let U := ((D \ G) ∪ avoid top V) ∪ R ∪ avoid top {x i}
  refine ⟨U,?_,?_⟩
  · apply (card_union_le ..).trans
    apply Nat.add_le_add _ (skip_card_one ..)
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ (card_image_le.trans used)
    apply (card_union_le ..).trans
    rw [card_sdiff_of_subset gsub]
    exact Nat.add_le_add little (skip_card top seen)
  intro j hj
  simp only [U,Finset.mem_union,not_or] at hj
  have yes : x j ∈ G := by
    by_contra no
    exact hj.1.1.1 (mem_sdiff.mpr ⟨src _,no⟩)
  refine ⟨?_,?_,?_,two _ yes⟩
  · intro hit
    exact hj.1.2 (mem_image.mpr ⟨x i + x j,hit,Nat.add_sub_cancel_left ..⟩)
  · intro t k
    cases k
    · exact skipped h.2 t
    exact skipped hj.1.1.2 t
  intro t same
  exact skipped hj.2 t (mem_singleton.mpr (show x i = x j from same).symm)

end
end MultiplicationBudget.Pools

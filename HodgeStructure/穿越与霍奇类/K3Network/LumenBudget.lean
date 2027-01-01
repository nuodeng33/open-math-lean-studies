import LumenSupport

namespace KSLumen

noncomputable section
variable {B E V : Type} [AddCommGroup B] [Module ℚ B]
    [Fintype E] [Fintype V]

theorem sum_bound (f : V → ℕ) (m : ℕ) (h : ∀ i, m ≤ f i) :
    Fintype.card V * m ≤ ∑ i, f i := by
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (f := fun _ => m) (g := f) (fun i _ => h i))

theorem budget [DecidableEq B]
    {b : E × Bool → B} (h : FreeSum b)
    (card : Fintype.card E = 45)
    (cent : V → B) (ends : E × Bool → V)
    (pair : ∀ i, b (i,false) + b (i,true) =
        cent (ends (i,false)) + cent (ends (i,true)))
    (S : V → Finset B)
    (hs : ∀ v p, b p ∈ S v)
    (hr : ∀ v, ∃ i : E, ∀ p, b (i,false) + b (i,true) - b p ∈ S v)
    (rank euler : V → ℕ)
    (minRank : ∀ v, 2 ≤ rank v) (count : ∀ v, (S v).card ≤ euler v)
    (a g : ℕ) (degree : ∑ v, rank v ≤ a) (volume : ∑ v, euler v ≤ 2*g + 88) :
    45 ≤ Fintype.card V ∧ 90 ≤ a ∧ 3961 ≤ g := by
  have hV := incidence h cent ends pair
  have hN : Fintype.card (E × Bool) = 90 := by simp [card]
  have hs' : ∀ v, 178 ≤ euler v := by
    intro v
    obtain ⟨i,hi⟩ := hr v
    have ht := support h (i,false) (i,true) (hs v) hi
    have := count v
    omega
  have hn := sum_bound rank 2 minRank
  have he := sum_bound euler 178 hs'
  omega

end

end KSLumen
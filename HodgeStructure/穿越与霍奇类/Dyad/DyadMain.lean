import DyadMinimum

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

variable {O : AddSubgroup H} {a : ι → H} {w : H}

theorem exactlyHalf [DecidableEq ι] (hm : Minimal O a w)
    (hc : comparison O a w P x) (h : Live P x) (j : ι) :
    (∀ s : Set ι, (∃ i, i ∉ s) →
      ∃ f : G →+ Phase, ∀ i ∈ s, ∀ n, f (x i n) = request j i n) ∧
    ((∃ f : G →+ Phase, ∀ i n, f (x i n) = request j i n) ↔ ¬P) ∧
    (∀ f : G →+ Phase, Set.Finite (Set.range f) → ∀ i n, f (x i n) = 0) ∧
    (∀ r : ℚ, 0 ≤ r →
      ((∃ f : G →+ Phase, ∀ i, Within r (f (x i 0)) (request j i 0)) ↔
        (¬P ∨ 1/2 ≤ r))) := by
  have t := testOfMinimum hm hc h
  exact ⟨properExact t j,permitted_iff t j,finiteZero t,fun _ hr => cost_iff t j hr⟩

theorem globalCriterion [DecidableEq ι] (hm : Minimal O a w)
    (hc : comparison O a w P x) (h : Live P x) (j : ι) :
    P ↔ ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      ¬∃ f : G →+ Phase, ∀ i, Within r (f (x i 0)) (request j i 0) := by
  have t := (exactlyHalf hm hc h j).2.2.2
  constructor
  · intro hp r hr ht hf
    exact ((t _ hr).mp hf).elim (fun hn => hn hp) (fun he => ht.not_ge he)
  · intro hy
    by_contra hn
    exact hy 0 le_rfl (half_pos zero_lt_one) ((t _ le_rfl).mpr (.inl hn))

end Dyad

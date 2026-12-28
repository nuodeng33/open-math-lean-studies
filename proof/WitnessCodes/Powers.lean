module

public import WitnessCodes.Scales

@[expose] public section
namespace MultiplicationBudget.WitnessCodes
open WitnessRows WitnessSampling Finset Module
noncomputable section

open SecondTerm MeasureTheory Filter Asymptotics
open scoped Topology Pointwise
variable {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {μ : ∀ n, Measure (Ω n)} {G : ∀ n, Set (Ω n)} {Y : ∀ n, Ω n → ι n → ℤ}
    {s e : ℕ → ℝ} {h : ℕ → ℕ}

/-- A simultaneous conclusion for every eligible set of terminal
values and every other subset of the integers of the same size. -/
def AllSums {α : Type} (n k l : ℕ) (x : α → ℤ) :=
  ∀ (A D : Finset ℤ) (M : ℕ), (A : Set ℤ) ⊆ Set.range x →
    A.card = D.card → sparse A M →
    (n:ℝ)/T n ^ k ≤ A.card → (M:ℝ) ≤ T n ^ l →
    A.card^2 ≤ 17*(A+D).card

lemma threshold (j k l : ℕ) :
    ∀ᶠ n in atTop, ∀ H M N : ℕ, (H:ℝ) ≤ T n ^ j →
      (n:ℝ)/T n ^ k ≤ N → (M:ℝ) ≤ T n ^ l → 2048*H^4*M ≤ N := by
  have hl := BudgetAsymptotics.Segment.negligible_power (j*4+l+k)
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2048)),
    T_atTop.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n small pt pn
  intro H M N hh hn hm
  have z : (0:ℝ) < n := by positivity
  have bound : 2048*(T n ^ j)^4*T n^l*T n^k ≤ n := by
    rw [div_lt_div_iff₀ z (by norm_num),pow_add,pow_add,pow_mul] at small
    linarith only [small]
  have cmp : 2048*(H:ℝ)^4*M ≤ N := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by gcongr) bound
  exact_mod_cast cmp

lemma outside (sizes : Scale h s) (k l : ℕ) :
    ∀ᶠ n in atTop, ∀ {α : Type} (x : α → ℤ), ¬failure (h n) x → AllSums n k l x := by
  obtain ⟨_,_,_,j,_,hs⟩ := sizes
  filter_upwards [threshold j k l, hs] with n large lim
  intro α x good A D M sub eq mult big low
  by_contra! small
  rw [eq] at big small
  exact good ⟨A,D,M,sub,eq,mult,large _ _ _ lim.2 big low,small⟩

end
end MultiplicationBudget.WitnessCodes

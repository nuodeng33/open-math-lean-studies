module

public import DiffuseObstruction.Decay

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open SecondTerm

variable {n h R j t r p K : ℕ} {γ C₀ C η : ℝ}
  {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}

theorem conflict (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t)
    (early : (p:ℝ) ≤ (1-γ)*n) (gap : ((totalCost n-r:ℕ):ℝ)*T n ≤ K*(n:ℝ)^2)
    (game : Branches n r fees initial states)
    (paid : r + ∑ i ∈ range n, fees i ≤ totalCost n)
    {A : Type} [Fintype A] [Nonempty A] (x : A → ℕ)
    (src : ∀ a, x a ∈ initial p) (mass : ∀ z, atom x z ≤ initialBound n h)
    (tail : ∀ z, atom (samples x (2^(j+layers t))) z ≤ atomBound n h t) : False := by
  have res := resources par.wide par.enough w.scale le_rfl w.cap w.size
  obtain ⟨scheme⟩ := res.valid w.scale le_rfl par.launch par.narrow
  have actual := lower scheme (show r ≤ totalCost n by omega)
  obtain ⟨g,path,many⟩ := calendar par w early gap fees paid
  have enough := res.slots
  obtain ⟨D,M,hD,hM,high,sz,clean⟩ := actual.success path (by omega) game
    (Nat.sub_le _ _) src mass tail
  have hz : 0 < minWidth h R j (layers t) n := by
    by_contra! zero
    have := res.ctrl.pos
    rw [Nat.eq_zero_of_le_zero zero,mul_zero] at this
    omega
  have required := w.many (par.time_budget w gap) hz (by have := par.wide;omega)
  exact clean (force w gap res.fits required game hD hM high sz)

theorem weighted_conflict (par : Parameters K h R j γ C₀ C η)
    (w : Window K h R j n t)
    (early : (p:ℝ) ≤ (1-γ)*n) (gap : ((totalCost n-r:ℕ):ℝ)*T n ≤ K*(n:ℝ)^2)
    (game : Branches n r fees initial states)
    (paid : r + ∑ i ∈ range n, fees i ≤ totalCost n)
    {A : Type} [Fintype A] (x : A → ℕ) {μ : A → ℝ} (prob : Probability μ)
    (src : ∀ a, x a ∈ initial p) (mass : ∀ z, weightAt x μ z ≤ C₀/n)
    (tail : ∀ L : ℕ, C*T n ≤ L → ∀ z, convolution x μ L z ≤ (n:ℝ)^(-(2+η))) : False := by
  obtain ⟨U,_,_,y,values,small,large⟩ := finite_law x prob (2^(j+layers t))
  apply conflict par w early gap game paid y
  · intro u
    obtain ⟨a,ha⟩ := values u
    exact ha ▸ src a
  · intro z
    apply ((small z).trans (mul_le_mul_of_nonneg_left (mass z) (by norm_num))).trans
    rw [←mul_div_assoc,initialBound]
    exact div_le_div_of_nonneg_right par.first (by positivity)
  intro z
  exact (large z).trans ((mul_le_mul_of_nonneg_left (tail _ (par.long w) z)
    (by norm_num)).trans (par.tail w))

end
end MultiplicationBudget.DiffuseObstruction

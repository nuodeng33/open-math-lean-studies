module

public import DiffuseObstruction.Witness

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open Polynomial SecondTerm BudgetAsymptotics.Circuit ReverseBounds

variable {F : Type} [Field F] {V : ℕ → Space F} {n r p : ℕ}

/-- Raw nonredundant prefixes, with both input orders allowed.
No common degree bound is part of this interface. -/
structure Prefixes (V : ℕ → Space F) (n : ℕ) : Prop where
  start : V 0 = inputs F
  step : ∀ i < n, ∃ f ∈ V i, ∃ g ∈ V i, f*g ∉ V i ∧ V (i+1) = adjoin (V i) (f*g)

lemma Prefixes.ordered (v : Prefixes V n) (i : ℕ) :
    ∃ f g : F[X], i < n →
      f ∈ V i ∧ g ∈ V i ∧ g.natDegree ≤ f.natDegree ∧
      f*g ∉ V i ∧ V (i+1) = adjoin (V i) (f*g) := by
  by_cases h : i < n
  · obtain ⟨a,ha,b,hb,out,next⟩ := v.step i h
    rcases le_total b.natDegree a.natDegree with ab|ba
    · exact ⟨a,b,fun _ => ⟨ha,hb,ab,out,next⟩⟩
    rw [mul_comm a b] at out next
    exact ⟨b,a,fun _ => ⟨hb,ha,ba,out,next⟩⟩
  exact ⟨0,0,fun hi => (h hi).elim⟩

lemma Prefixes.route (v : Prefixes V n) : ∃ (P : Route F) (b : ℕ), P.Valid b n ∧ P.V = V := by
  choose f g h using v.ordered
  let b := (range n).sup fun i => (f i*g i).natDegree
  refine ⟨⟨V,f,g⟩,b,⟨v.start,?_⟩,rfl⟩
  intro i hi
  obtain ⟨hf,hg,ord,out,next⟩ := h i hi
  exact ⟨hf,hg,ord,le_sup (f := fun i => (f i*g i).natDegree) (mem_range.mpr hi),out,next⟩

theorem raw_witness [CharZero F] {γ C₀ C η : ℝ} {y : F[X]}
    (v : Prefixes V n) (hit : y ∈ V n) (deg : y.natDegree = r)
    (ind : AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val))
    (pos : 0 < γ) (early : (p:ℝ) ≤ (1-γ)*n)
    {S : Finset ℕ} (src : ∀ d ∈ S, ∃ f ∈ V p, f ≠ 0 ∧ f.natDegree = d)
    {μ : S → ℝ} (prob : Probability μ)
    (mass : ∀ i, μ i ≤ C₀/n) (nonneg : 0 ≤ C₀)
    (tail : ∀ L : ℕ, C*T n ≤ L → ∀ z, convolution (fun i : S => i.val) μ L z ≤
      (n:ℝ)^(-(2+η))) : Witness n r γ C₀ C η := by
  obtain ⟨P,b,good,rfl⟩ := v.route
  have le : p ≤ n := by
    exact_mod_cast (show (p:ℝ) ≤ n by
      linarith only [early,mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) n)])
  apply real_law good hit deg ind early _ prob mass nonneg tail
  intro d hd
  exact (good.pivots le d).mpr (src d hd)

end
end MultiplicationBudget.DiffuseObstruction

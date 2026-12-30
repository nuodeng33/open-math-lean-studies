import KSFullLocalOptimalDominates

namespace KSLocalOptimal
open CategoryTheory CategoryTheory.Limits KSJet KSResidue KSLocalSize DerivedCategory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
open scoped KSProbe
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i n : ℤ} {K L : Object p}

def optimal (K : Object p) (n : ℤ) : Prop :=
  (∃ L : Object p, Nonempty (HomotopyEquiv K L) ∧ L.IsStrictlyGE (-n) ∧ L.IsStrictlyLE n ∧
    L.IsKProjective ∧ ∀ i, framed L i (profile n i)) ∧
  ∀ L : Object p, L.IsKProjective → dominates L K →
    ∀ (i : ℤ) (m : ℕ), admits L i m → profile n i ≤ m

theorem present [FiniteDimensional ℂ M] (h : KSActiveChart.records K (simple M) A X)
    (w : ∀ x, X p x=0) (hn : 0≤n) (e : ∀ i, Module.finrank ℂ (A i)=profile n i) :
    optimal K n := by
  obtain ⟨u,⟨t⟩⟩ := h
  have g : ∀ i, framed (stalk u p) i (profile n i) := fun i => e i ▸ frame u p i
  have q := qualified hn g
  refine ⟨⟨stalk u p,⟨t⟩,boundedBelow hn g,boundedAbove hn g,q,g⟩,?_⟩
  intro L d a i m v
  obtain ⟨iso⟩ := along t
  rw [←e i]
  exact controls u w (transport iso a) v

theorem fromChart (t : KSActiveChart.Chart K n) : optimal K n := by
  cases t with
  | center M a h => exact present h (fun _ => rfl) (by decide) (center M a)
  | single M a q b m u h => exact present h (KSLocus.zeroSingle u) (by decide) (column M a)
  | pair q m u h => exact present h (KSLocus.zeroPair u) (by decide) entire

end
end KSLocalOptimal
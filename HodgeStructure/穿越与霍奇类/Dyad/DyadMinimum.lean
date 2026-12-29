import DyadCircuit

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

open Finset

structure Minimal (O : AddSubgroup H) (a : ι → H) (w : H) : Prop where
  formula : w - ∑ i, a i ∈ O
  needed : ∀ s : Finset ι, w - ∑ i ∈ s, a i ∈ O → s = univ

def comparison (O : AddSubgroup H) (a : ι → H) (w : H) (P : Prop)
    (x : ι → ℕ → G) : Prop :=
  ∀ s : Finset ι, ∑ i ∈ s, x i 0 = 0 →
    (∑ i ∈ s, a i ∈ O) ∨ (P ∧ w - ∑ i ∈ s, a i ∈ O)

variable {O : AddSubgroup H} {a : ι → H} {w : H}

theorem minimalIndep (hm : Minimal O a w) {s : Finset ι} (h : ∑ i ∈ s, a i ∈ O) :
    s = ∅ := by
  classical
  have ht := O.add_mem hm.formula h
  have ht' : w - ∑ i ∈ sᶜ, a i ∈ O := by
    rw [←sum_add_sum_compl s a] at ht
    rwa [show w - (∑ i ∈ s, a i + ∑ i ∈ sᶜ, a i) + ∑ i ∈ s, a i =
      w - ∑ i ∈ sᶜ, a i by abel] at ht
  have e := hm.needed sᶜ ht'
  exact compl_eq_top.mp e

theorem circuitOfMinimum (hm : Minimal O a w) (hc : comparison O a w P x) :
    Circuit P x := by
  intro s hz
  rcases hc s hz with h|⟨hp,h⟩
  · exact Or.inl (minimalIndep hm h)
  · exact Or.inr ⟨hm.needed _ h,hp⟩

theorem testOfMinimum (hm : Minimal O a w) (hc : comparison O a w P x)
    (h : Live P x) : Test P x := ofCircuit h (circuitOfMinimum hm hc)

end Dyad

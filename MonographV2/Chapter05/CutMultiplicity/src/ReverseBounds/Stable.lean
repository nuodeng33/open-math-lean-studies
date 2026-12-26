module

public import ReverseBounds.Parameters
public import ReverseBounds.Pivots

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {S T : IntermediateField ℚ K}
  {p q : K[X]} {V : Space K} {D : Finset ℕ}

/-- Coefficientwise images under linear functionals still belong to the old space.
This formulation avoids any prior choice of a rational echelon basis. -/
def Defined (S : IntermediateField ℚ K) (V : Space K) : Prop :=
  ∀ T : IntermediateField ℚ K, S ≤ T → ∀ f : Module.Dual T K, ∀ p ∈ V, act f p ∈ V

theorem Defined.mono (h : Defined S V) (h' : S ≤ T) : Defined T V :=
  fun U hU => h U (h'.trans hU)

theorem Defined.extend (h : Defined S V) (hp : Over S p) : Defined S (adjoin V p) := by
  intro T hT f q hq
  obtain ⟨u,hu,c,rfl⟩ := split_mem hq
  rw [act_add,act_scaled f (hp.mono hT)]
  exact (adjoin V p).add_mem (old_mem (h _ hT f u hu))
    ((adjoin V p).smul_mem _ (new_mem _ _))

theorem inputs_defined (S : IntermediateField ℚ K) : Defined S (inputs K) := by
  intro T _ f p hp
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hp
  have h₁ : Over T 1 := by
    intro j
    rw [coeff_one]
    split <;> simp
  have hX : Over T X := by
    intro j
    rw [coeff_X]
    split <;> simp
  rw [act_add,act_scaled f h₁,act_scaled f hX]
  exact Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩

/-- Recover the first input by its coefficients at all possible pivot degrees. -/
theorem Defined.known (h : Defined S V) (piv : Pivots V D) (hp : p ∈ V)
    (paid : ∀ j ∈ D, j ≤ p.natDegree → p.coeff j ∈ S) : Over S p := by
  apply over_of_killed
  intro f h₀
  by_contra ne
  have hq := piv.mem (h S le_rfl f p hp) ne
  have hn := paid _ hq (degree_act f le_rfl)
  apply (leadingCoeff_ne_zero.mpr ne)
  rw [← coeff_natDegree,coeff_act]
  exact scalar_zero f h₀ hn

/-- At a missing degree above z the second coefficient is forced. Here the
old correction q need not itself be defined over the smaller field. -/
theorem Defined.partner (h : Defined S V) (piv : Pivots V D)
    {g : K[X]} (hg : g ∈ V) (gp : g.natDegree ≤ p.natDegree)
    (hp : Over S p) (pn : p ≠ 0) (hq : q ∈ V) {z : ℕ}
    (cap : (p*g-q).natDegree ≤ z)
    (paid : ∀ j ∈ D, j ≤ p.natDegree → p.natDegree+j ≤ z ∨ p.natDegree+j ∈ D →
      g.coeff j ∈ S) : Over S g := by
  apply over_of_killed
  intro f h₀
  by_contra ne
  have ha := h S le_rfl f g hg
  have hb := h S le_rfl f q hq
  have hprod : p*act f g = act f (p*g-q)+act f q := by
    rw [← act_mul f hp,← act_add,sub_add_cancel]
  have eq : (p*act f g).natDegree = p.natDegree+(act f g).natDegree :=
    natDegree_mul pn ne
  have cover : p.natDegree+(act f g).natDegree ≤ z ∨ p.natDegree+(act f g).natDegree ∈ D := by
    rw [← eq]
    rcases le_or_gt (p*act f g).natDegree z with small|big
    · exact Or.inl small
    right
    have hdeg := degree_act f cap
    have lt : (act f (p*g-q)).natDegree < (act f q).natDegree := by
      have he := (natDegree_add_le (act f (p*g-q)) (act f q))
      rw [← hprod] at he
      omega
    have nq : act f q ≠ 0 := by
      rintro hz
      rw [hz,natDegree_zero] at lt
      omega
    rw [hprod,natDegree_add_eq_right_of_natDegree_lt lt]
    exact piv.mem hb nq
  have hn := paid _ (piv.mem ha ne) (degree_act f gp) cover
  apply (leadingCoeff_ne_zero.mpr ne)
  rw [← coeff_natDegree,coeff_act]
  exact scalar_zero f h₀ hn

end
end MultiplicationBudget.ReverseBounds

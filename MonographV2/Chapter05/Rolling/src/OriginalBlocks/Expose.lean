module

public import OriginalBlocks.Fibers

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset
noncomputable section

variable {A I B : Type} [Fintype A] [Fintype I] [Fintype B]

def labels (lab : A → I) (q : ℕ) (p : Fin q → A) : Fin q → I := fun j => lab (p j)

def fiber (lab : A → I) (i : I) := {a : A // lab a = i}

instance instFiberFintype (lab : A → I) (i : I) : Fintype (fiber lab i) := by
  classical
  unfold fiber
  infer_instance

/-- The actual exposed-label fiber is exactly a dependent product of blocks. -/
def fiberEquiv (lab : A → I) (q : ℕ) (l : Fin q → I) :
    {p : Fin q → A // labels lab q p = l} ≃ (∀ j, fiber lab (l j)) where
  toFun p j := ⟨p.1 j,congrFun p.2 j⟩
  invFun p := ⟨fun j => (p j).1,funext fun j => (p j).2⟩
  left_inv p := by ext j; rfl
  right_inv p := by funext j; exact Subtype.ext rfl

/-- Split the uniform draw tuple by its actual exposed labels, without
assuming an abstract conditional law. -/
theorem exposed_sum (lab : A → I) (q : ℕ) (f : (Fin q → A) → ℝ) :
    (∑ p, f p) = ∑ l : Fin q → I, ∑ p : ∀ j, fiber lab (l j), f (fun j => (p j).1) := by
  classical
  let E := Equiv.sigmaFiberEquiv (labels lab q)
  have he := Fintype.sum_equiv E (fun z => f z.2.1) f (fun _ => rfl)
  rw [← he,Fintype.sum_sigma]
  apply sum_congr rfl
  intro l hl
  exact Fintype.sum_equiv (fiberEquiv lab q l) _ _ (fun _ => rfl)

/-- Each exposed label tuple has exactly its conditional product fiber count,
hence probability equal to the product of the marginal block masses. -/
def blockMass (lab : A → I) (i : I) : ℝ :=
  (Fintype.card (fiber lab i):ℝ)/Fintype.card A

omit [Fintype I] in
lemma exposed_mass (lab : A → I) (q : ℕ) (l : Fin q → I) :
    (Fintype.card (∀ j, fiber lab (l j)):ℝ)/(Fintype.card A:ℝ)^q =
      ∏ j, blockMass lab (l j) := by
  unfold blockMass
  rw [Fintype.card_pi,Nat.cast_prod,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

lemma blockMass_total (lab : A → I) (hA : 0 < (Fintype.card A:ℝ)) :
    ∑ i, blockMass lab i = 1 := by
  classical
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv lab)
  rw [Fintype.card_sigma] at hc
  unfold blockMass
  rw [← sum_div]
  have he : (∑ i, (Fintype.card (fiber lab i):ℝ)) = (Fintype.card A:ℝ) := by
    exact_mod_cast hc
  rw [he,div_self hA.ne']

omit [Fintype I] in
lemma blockMass_nonneg (lab : A → I) (i : I) : 0 ≤ blockMass lab i := by
  unfold blockMass
  positivity

end
end MultiplicationBudget.OriginalBlocks

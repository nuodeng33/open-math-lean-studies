import ShiftLabel.Necessary
import ShiftLabel.Special
import ShiftLabel.Adjoin

/-! Generic degree-six obstruction to a bounded displacement residue.
The parameter family may include any additional independent coordinates.
The argument uses d as a free parameter after eliminating Y17. -/
namespace MultiplicationBudget.Ch3Shift
noncomputable section
open Polynomial
set_option maxHeartbeats 2000000
variable {ι E : Type*} [Field E] [Algebra ℚ E]

def labelFamily (e : Label ↪ ι) (i : ℕ) : MvPolynomial ι ℚ :=
  if h : marked i = true then MvPolynomial.X (e ⟨i,h⟩) else 0

def parameterPolynomial (e : Label ↪ ι) : (MvPolynomial ι ℚ)[X] :=
  cross (cv (labelFamily e))

def specializeAt (e : Label ↪ ι) : MvPolynomial ι ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (Function.extend e (fun j => specialization j.val) (fun _ => 0))

theorem parameter_map (e : Label ↪ ι) (ψ : MvPolynomial ι ℚ →ₐ[ℚ] E)
    (x : ℕ → E) (h : ∀ i : Label, ψ (MvPolynomial.X (e i)) = x i.val) :
    (parameterPolynomial e).map ψ.toRingHom = cross (cv x) := by
  rw [parameterPolynomial,cross_map]
  change cross (ψ ∘ cv (labelFamily e)) = _
  rw [cv_map]
  apply congrArg cross
  apply cv_labels
  intro i hi
  rw [Function.comp_apply,labelFamily,dite_eq_left hi]
  exact h ⟨i,hi⟩

theorem parameter_specializes (e : Label ↪ ι) :
    (parameterPolynomial e).map (specializeAt e).toRingHom = published (X : ℚ[X]) := by
  rw [← special_cross]
  apply parameter_map
  intro i
  rw [specializeAt,MvPolynomial.aeval_X,e.injective.extend_apply]

theorem parameter_irreducible (e : Label ↪ ι) :
    let q := (parameterPolynomial e).map
      (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)))
    q.natDegree = 6 ∧ Irreducible q :=
  sextic_specializes _ _ _ (cross_bound _) (parameter_specializes e)

theorem bounded_rows_degree (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (e : Label ↪ ι) (x : ℕ → E) (hxy : ∀ i : Label, y (e i) = x i.val)
    (hz : Vanishing x) :
    6 ∣ Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E := by
  refine adjoin_root_six y hy (parameterPolynomial e) _ (cross_bound _)
    (parameter_specializes e) (x 5) ?_
  have h : ∀ i : Label, MvPolynomial.aeval y (MvPolynomial.X (e i) : MvPolynomial ι ℚ) = x i.val := by
    intro i
    rw [MvPolynomial.aeval_X,hxy]
  rw [parameter_map e (MvPolynomial.aeval y) x h]
  exact row_root x hz

theorem bounded_rows_excluded (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (e : Label ↪ ι) (x : ℕ → E) (hxy : ∀ i : Label, y (e i) = x i.val)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E)) :
    ¬ Vanishing x := by
  intro hz
  obtain ⟨k,hk⟩ := bounded_rows_degree y hy e x hxy hz
  obtain ⟨n,hn⟩ := ho
  omega

#print axioms parameter_specializes
#print axioms parameter_irreducible
#print axioms bounded_rows_degree
#print axioms bounded_rows_excluded
end
end MultiplicationBudget.Ch3Shift

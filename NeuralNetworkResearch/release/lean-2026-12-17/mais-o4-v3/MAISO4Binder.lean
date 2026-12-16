import MAISO4LocalValues

/-! # Quantifying whole real parameter vectors and exact neighborhood tests -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

variable {A : Type} [Fintype A]

def someTuple (p : Formula (A ⊕ ι)) : Formula ι :=
  Formula.existsFin <| p.rename (Sum.map (Fintype.equivFin A) id)

@[simp] theorem someTuple_iff (p : Formula (A ⊕ ι)) (x : ι → ℝ) :
    (someTuple p).Holds x ↔ ∃ v : A → ℝ, p.Holds (Sum.elim v x) := by
  simp only [someTuple,Formula.holds_existsFin,Formula.holds_rename]
  let e := Fintype.equivFin A
  have h (v : Fin (Fintype.card A) → ℝ) :
      (Sum.elim v x) ∘ Sum.map e id = Sum.elim (v ∘ e) x := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v ∘ e,by rw [← h]; exact hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨v ∘ e.symm,?_⟩
    have hi : (v ∘ e.symm) ∘ e = v := by funext i; simp
    change p.Holds ((Sum.elim (v ∘ e.symm) x) ∘ Sum.map e id)
    rwa [h,hi]

def everyTuple (p : Formula (A ⊕ ι)) : Formula ι :=
  .not <| someTuple (.not p)

@[simp] theorem everyTuple_iff (p : Formula (A ⊕ ι)) (x : ι → ℝ) :
    (everyTuple p).Holds x ↔ ∀ v : A → ℝ, p.Holds (Sum.elim v x) := by
  simp [everyTuple, Formula.Holds]

def inBall (r : E ι) (v w : A → E ι) : Formula ι :=
  .allFinite fun i => .and ((v i-w i).lt r) ((w i-v i).lt r)

theorem inBall_iff (x : ι → ℝ) {r : E ι} (hr : 0 < E.val x r) (v w : A → E ι) :
    (inBall r v w).Holds x ↔ dist (E.val x ∘ v) (E.val x ∘ w) < E.val x r := by
  rw [inBall,Formula.holds_allFinite,dist_pi_lt_iff hr]
  apply forall_congr'
  intro i
  simp only [Formula.Holds,E.lt_iff,E.val_sub,Real.dist_eq,abs_lt,Function.comp_apply]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def implies (f g : Formula ι) : Formula ι := .not (.and f (.not g))

@[simp] theorem implies_iff (f g : Formula ι) (x : ι → ℝ) :
    (implies f g).Holds x ↔ (f.Holds x → g.Holds x) := by simp [implies,Formula.Holds]

#print axioms someTuple_iff
#print axioms inBall_iff

end
end MAIS.O4.Select

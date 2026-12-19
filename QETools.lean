module

public import MAISRealQuantifierElimination
public import FiniteDecision

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

abbrev P (I : Type) := MvPolynomial I ℚ

def eqP (u v : P I) : Formula I := .atom (u-v) 0
def ltP (u v : P I) : Formula I := .atom (v-u) 1
def leP (u v : P I) : Formula I := .not (ltP v u)
def impP (f g : Formula I) : Formula I := .not (.and f (.not g))

@[simp] lemma eqP_iff (x : I → ℝ) (u v : P I) :
    (eqP u v).Holds x ↔ aeval x u = aeval x v := by
  simp [eqP,Formula.Holds,sign_eq_zero_iff,sub_eq_zero]

@[simp] lemma ltP_iff (x : I → ℝ) (u v : P I) :
    (ltP u v).Holds x ↔ aeval x u < aeval x v := by
  simp [ltP,Formula.Holds,sign_eq_one_iff,sub_pos]

@[simp] lemma leP_iff (x : I → ℝ) (u v : P I) :
    (leP u v).Holds x ↔ aeval x u ≤ aeval x v := by
  change (¬(ltP v u).Holds x) ↔ _
  rw [ltP_iff,not_lt]

@[simp] lemma impP_iff (x : I → ℝ) (f g : Formula I) :
    (impP f g).Holds x ↔ (f.Holds x → g.Holds x) := by
  simp [impP,Formula.Holds]

/-- Same finite-tuple binder as MAISO4Binder, without importing the O4 model. -/
def existsVec [Fintype A] (f : Formula (A ⊕ I)) : Formula I :=
  Formula.existsFin (f.rename (Sum.map (Fintype.equivFin A) id))

@[simp] lemma existsVec_iff [Fintype A] (x : I → ℝ) (f : Formula (A ⊕ I)) :
    (existsVec f).Holds x ↔ ∃ v : A → ℝ, f.Holds (Sum.elim v x) := by
  rw [existsVec,Formula.holds_existsFin]
  simp only [Formula.holds_rename]
  let e := Fintype.equivFin A
  have h (v : Fin (Fintype.card A) → ℝ) :
      (Sum.elim v x) ∘ Sum.map e id = Sum.elim (v ∘ e) x := by
    funext i; cases i <;> rfl
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v ∘ e,by rw [← h]; exact hv⟩
  rintro ⟨v,hv⟩
  refine ⟨v ∘ e.symm,?_⟩
  have hi : (v ∘ e.symm) ∘ e = v := by funext i; simp
  change f.Holds ((Sum.elim (v ∘ e.symm) x) ∘ Sum.map e id)
  rwa [h,hi]

def everyVec [Fintype A] (f : Formula (A ⊕ I)) : Formula I := .not (existsVec (.not f))

@[simp] lemma everyVec_iff [Fintype A] (x : I → ℝ) (f : Formula (A ⊕ I)) :
    (everyVec f).Holds x ↔ ∀ v : A → ℝ, f.Holds (Sum.elim v x) := by
  simp [everyVec,Formula.Holds]

def up (u : P I) : P (A ⊕ I) := rename Sum.inr u
def bound (a : A) : P (A ⊕ I) := X (.inl a)

@[simp] lemma up_eval (x : I → ℝ) (v : A → ℝ) (u : P I) :
    aeval (Sum.elim v x) (up u) = aeval x u := by
  rw [up,aeval_rename]
  rfl
@[simp] lemma bound_eval (x : I → ℝ) (v : A → ℝ) (a : A) :
    aeval (Sum.elim v x) (bound a) = v a := by
  simp [bound]

abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
def vec (x : I → ℝ) (u : Fin n → P I) : R n := WithLp.toLp 2 fun k => aeval x (u k)

@[simp] lemma vec_apply (x : I → ℝ) (u : Fin n → P I) (k : Fin n) :
    vec x u k = aeval x (u k) := rfl

@[simp] lemma vec_up (x : I → ℝ) (v : A → ℝ) (u : Fin n → P I) :
    vec (Sum.elim v x) (fun k => up (u k)) = vec x u := by
  ext k; simp

def dotP (u v : Fin n → P I) := ∑ k, u k*v k

@[simp] lemma dotP_eval (x : I → ℝ) (u v : Fin n → P I) :
    aeval x (dotP u v) = ⟪vec x u,vec x v⟫ := by
  simp [dotP,Algebraic.euclidean_product]

#print axioms existsVec_iff
end Dictionary.QE

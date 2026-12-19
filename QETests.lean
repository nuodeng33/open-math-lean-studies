module

public import QEMerge

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

variable [Fintype A]

def recoverP (lam : P I) (y : A → Vec I n) (p : A → P I) (V : MatrixP I n m)
    (ε : P I) : Formula I :=
  everyVec (A := MatrixSlot n m)
    (impP (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i))
      matrixSlot (bound none)) (matchP (raised V) matrixSlot (up ε)))

def mergeP (lam : P I) (y : A → Vec I n) (p : A → P I) (V : MatrixP I n m)
    (ε δ : P I) : Formula I :=
  everyVec (A := MatrixSlot n m)
    (impP (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) matrixSlot (bound none))
      (mixP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) (raised V)
        matrixSlot (up ε) (up δ)))

lemma recover_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I)
    (V : MatrixP I n m) (ε : P I) :
    (recoverP lam y p V ε).Holds x ↔
      ∀ B : Fin m → R n, ∀ r, Algebraic.Lowest (aeval x lam)
        (fun i => vec x (y i)) (fun i => aeval x (p i)) B r →
        Algebraic.Match (mat x V) B (aeval x ε) := by
  simp only [recoverP,everyVec_iff,impP_iff,lowest_iff,up_eval,vec_up,matrix_eval,bound_eval,
    match_iff,raised_eval]
  exact bundle_all (fun B r => Algebraic.Lowest (aeval x lam) (fun i => vec x (y i))
    (fun i => aeval x (p i)) B r → Algebraic.Match (mat x V) B (aeval x ε))

lemma merge_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I)
    (V : MatrixP I n m) (ε δ : P I) :
    (mergeP lam y p V ε δ).Holds x ↔
      ∀ B : Fin m → R n, ∀ r, Algebraic.Lowest (aeval x lam)
        (fun i => vec x (y i)) (fun i => aeval x (p i)) B r →
        Algebraic.Mix (aeval x lam) (fun i => vec x (y i)) (fun i => aeval x (p i))
          (mat x V) B (aeval x ε) (aeval x δ) := by
  simp only [mergeP,everyVec_iff,impP_iff,lowest_iff,up_eval,vec_up,matrix_eval,bound_eval,
    mix_iff,raised_eval]
  exact bundle_all (fun B r => Algebraic.Lowest (aeval x lam) (fun i => vec x (y i))
    (fun i => aeval x (p i)) B r → Algebraic.Mix (aeval x lam)
      (fun i => vec x (y i)) (fun i => aeval x (p i)) (mat x V) B (aeval x ε) (aeval x δ))

/-- Free coordinates: every datum, probability, true column, penalty and tolerances. -/
abbrev Input (A : Type) (n m : ℕ) := A × Fin n ⊕ A ⊕ Fin m × Fin n ⊕ Fin 3
abbrev vars : A → Vec (Input A n m) n := fun i k => X (.inl (i,k))
abbrev probs : A → P (Input A n m) := fun i => X (.inr (.inl i))
abbrev features : MatrixP (Input A n m) n m := fun j k => X (.inr (.inr (.inl (j,k))))
abbrev param (i : Fin 3) : P (Input A n m) := X (.inr (.inr (.inr i)))

def allRecover (A : Type) [Fintype A] (n m : ℕ) : Formula (Input A n m) :=
  recoverP (param 0) vars probs features (param 1)
def allMerge (A : Type) [Fintype A] (n m : ℕ) : Formula (Input A n m) :=
  mergeP (param 0) vars probs features (param 1) (param 2)
def attained (A : Type) [Fintype A] (n m : ℕ) : Formula (Unit ⊕ Input A n m) :=
  minimumP m (up (param 0)) (fun i k => up (vars i k)) (fun i => up (probs i)) (bound ())

variable [MeasurableSpace A] [MeasurableSingletonClass A] (Y : A → R n) (ν : Measure A)
   [IsFiniteMeasure ν] (V : Dict (R n) m) {lam : ℝ} (ε δ : ℝ)

def pack (lam ε δ : ℝ) : Input A n m → ℝ :=
  Sum.elim (fun a => Y a.1 a.2)
    (Sum.elim (fun i => ν.real {i}) (Sum.elim (fun a => (V a.1 : R n) a.2) ![lam,ε,δ]))

theorem recovery_region (hl : 0 < lam) :
    (allRecover A n m).eliminate.run (pack Y ν V lam ε δ) = true ↔
      ∀ U, Optimal lam (ν.map Y) U → Recovers V U ε := by
  rw [Formula.eliminate_correct, allRecover, recover_iff, Algebraic.recovery_test Y ν hl]
  simp only [param,probs,aeval_X]
  have hy (i : A) : vec (pack Y ν V lam ε δ) (vars i) = Y i := by
    ext k; simp [vars,pack]
  have hv : mat (pack Y ν V lam ε δ) features = Algebraic.raw V := by
    ext i k; simp [mat,features,pack,Algebraic.raw]
  simp only [hy,hv]
  rfl

theorem merge_region (hl : 0 < lam) :
    (allMerge A n m).eliminate.run (pack Y ν V lam ε δ) = true ↔
      ∀ U, Optimal lam (ν.map Y) U → LiveMerge lam (ν.map Y) V U ε δ := by
  rw [Formula.eliminate_correct, allMerge, merge_iff, Algebraic.merge_test Y ν hl]
  simp only [param,probs,aeval_X]
  have hy (i : A) : vec (pack Y ν V lam ε δ) (vars i) = Y i := by
    ext k; simp [vars,pack]
  have hv : mat (pack Y ν V lam ε δ) features = Algebraic.raw V := by
    ext i k; simp [mat,features,pack,Algebraic.raw]
  simp only [hy,hv]
  rfl

theorem attained_region (hl : 0 < lam) (r : ℝ) :
    (attained A n m).eliminate.run (Sum.elim (fun _ => r) (pack Y ν V lam ε δ)) = true ↔
      ∃ U : Dict (R n) m, Optimal lam (ν.map Y) U ∧ r = objective lam (ν.map Y) U := by
  rw [Formula.eliminate_correct,attained,minimum_iff]
  simp only [up_eval,vec_up,bound_eval,param,probs,aeval_X]
  have hy (i : A) : vec (pack Y ν V lam ε δ) (vars i) = Y i := by
    ext k; simp [vars,pack]
  simp only [hy]
  change (∃ B : Fin m → R n, Algebraic.Lowest lam Y (fun i => ν.real {i}) B r) ↔ _
  simp_rw [Algebraic.lowest Y ν hl]
  constructor
  · rintro ⟨B,U,_,h,ho⟩; exact ⟨U,ho,h⟩
  rintro ⟨U,ho,h⟩
  exact ⟨_,U,rfl,h,ho⟩

#print axioms recovery_region
#print axioms merge_region
#print axioms attained_region
end Dictionary.QE

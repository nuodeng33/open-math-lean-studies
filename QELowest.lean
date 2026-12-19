module

public import QEGraph

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

abbrev MatrixSlot (n m : ℕ) := Option (Fin m × Fin n)
def matrixSlot : MatrixP (MatrixSlot n m ⊕ I) n m := fun j k => bound (some (j,k))
def read (v : MatrixSlot n m → ℝ) (j : Fin m) : R n :=
  WithLp.toLp 2 fun k => v (some (j,k))
def write (B : Fin m → R n) (r : ℝ) : MatrixSlot n m → ℝ := fun a =>
  Option.elim a r (fun p => B p.1 p.2)

@[simp] lemma read_write (B : Fin m → R n) (r : ℝ) : read (write B r) = B := by
  ext; rfl
@[simp] lemma write_score (B : Fin m → R n) (r : ℝ) : write B r none = r := rfl
@[simp] lemma matrix_eval (x : I → ℝ) (v : MatrixSlot n m → ℝ) :
    mat (Sum.elim v x) matrixSlot = read v := by
  ext; simp [mat,matrixSlot,read]

lemma bundle_all (Q : (Fin m → R n) → ℝ → Prop) :
    (∀ v, Q (read v) (v none)) ↔ ∀ B r, Q B r := by
  constructor
  · intro h B r
    simpa using h (write B r)
  exact fun h v => h _ _

variable [Fintype A]

def lowestP (lam : P I) (y : A → Vec I n) (p : A → P I) (B : MatrixP I n m)
    (r : P I) : Formula I :=
  .and (graphP lam y p B r)
    (everyVec (A := MatrixSlot n m)
      (impP (graphP (up lam) (fun i k => up (y i k)) (fun i => up (p i))
         matrixSlot (bound none)) (leP (up r) (bound none))))

@[simp] lemma lowest_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I)
    (B : MatrixP I n m) (r : P I) :
    (lowestP lam y p B r).Holds x ↔ Algebraic.Lowest (aeval x lam)
      (fun i => vec x (y i)) (fun i => aeval x (p i)) (mat x B) (aeval x r) := by
  simp only [lowestP,Formula.Holds,graph_iff,everyVec_iff,impP_iff,leP_iff,up_eval,
    vec_up,matrix_eval,bound_eval,Algebraic.Lowest]
  exact and_congr_right fun _ => bundle_all (fun B' r' => Algebraic.Graph (aeval x lam)
    (fun i => vec x (y i)) (fun i => aeval x (p i)) B' r' → aeval x r ≤ r')

def minimumP (m : ℕ) (lam : P I) (y : A → Vec I n) (p : A → P I) (r : P I) : Formula I :=
  existsVec (A := MatrixSlot n m)
    (lowestP (up lam) (fun i k => up (y i k)) (fun i => up (p i)) matrixSlot (up r))

@[simp] lemma minimum_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I) (r : P I) :
    (minimumP m lam y p r).Holds x ↔ ∃ B : Fin m → R n, Algebraic.Lowest (aeval x lam)
      (fun i => vec x (y i)) (fun i => aeval x (p i)) B (aeval x r) := by
  simp only [minimumP,existsVec_iff,lowest_iff,up_eval,vec_up,matrix_eval]
  exact ⟨fun ⟨v,hv⟩ => ⟨read v,hv⟩,fun ⟨B,hB⟩ => ⟨write B 0,by simpa⟩⟩

def matchP (V B : MatrixP I n m) (ε : P I) : Formula I :=
  .anyFinite fun τ : Equiv.Perm (Fin m) =>
    .allFinite fun j => leP (1-ε) (dotP (B (τ j)) (V j))

@[simp] lemma match_iff (x : I → ℝ) (V B : MatrixP I n m) (ε : P I) :
    (matchP V B ε).Holds x ↔ Algebraic.Match (mat x V) (mat x B) (aeval x ε) := by
  simp only [matchP,Formula.holds_anyFinite,Formula.holds_allFinite,leP_iff,dotP_eval,map_sub,map_one]
  rfl

#print axioms minimum_iff
#print axioms match_iff
end Dictionary.QE

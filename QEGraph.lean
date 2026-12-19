module

public import QETools

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

abbrev Vec (I : Type) (n : ℕ) := Fin n → P I
abbrev MatrixP (I : Type) (n m : ℕ) := Fin m → Vec I n

def raised (B : MatrixP I n m) : MatrixP (J ⊕ I) n m := fun j k => up (B j k)

def residualP (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : Vec I n :=
  fun k => y k - ∑ j, z j * B j k

def code (x : I → ℝ) (z : Vec I m) : Code m := fun j => aeval x (z j)
def mat (x : I → ℝ) (B : MatrixP I n m) : Fin m → R n := fun j => vec x (B j)

@[simp] lemma raised_eval (x : I → ℝ) (v : J → ℝ) (B : MatrixP I n m) :
    mat (Sum.elim v x) (raised B) = mat x B := by
  funext j; exact vec_up x v (B j)

@[simp] lemma residual_eval (x : I → ℝ) (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) :
    vec x (residualP y B z) = Algebraic.residual (vec x y) (mat x B) (code x z) := by
  ext k
  have he (v : Fin m → R n) : (∑ j, v j) k = ∑ j, v j k :=
    map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) k) v Finset.univ
  simp [Algebraic.residual,residualP,code,mat,he]

def statP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : Formula I :=
  .and (.allFinite fun j => leP 0 (z j))
    (.and (.allFinite fun j => leP (dotP (residualP y B z) (B j)) lam)
      (.allFinite fun j => eqP (z j * (lam - dotP (residualP y B z) (B j))) 0))

@[simp] lemma stat_iff (x : I → ℝ) (lam : P I) (y : Vec I n) (B : MatrixP I n m)
    (z : Vec I m) :
    (statP lam y B z).Holds x ↔
      Algebraic.Stationary (aeval x lam) (vec x y) (mat x B) (code x z) := by
  simp only [statP,Formula.Holds,Formula.holds_allFinite,leP_iff,eqP_iff,map_zero,
    dotP_eval,residual_eval,map_mul,map_sub]
  rfl

def valueP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (z : Vec I m) : P I :=
  dotP (residualP y B z) (residualP y B z) * C (1/2) + lam * ∑ j, z j

@[simp] lemma value_eval (x : I → ℝ) (lam : P I) (y : Vec I n) (B : MatrixP I n m)
    (z : Vec I m) :
    aeval x (valueP lam y B z) =
      Algebraic.value (aeval x lam) (vec x y) (mat x B) (code x z) := by
  simp only [valueP,Algebraic.value,map_add,map_mul,aeval_C,dotP_eval,residual_eval,map_sum,code]
  norm_num
  <;> ring

variable [Fintype A]

def graphP (lam : P I) (y : A → Vec I n) (p : A → P I) (B : MatrixP I n m)
    (r : P I) : Formula I :=
  .and (.allFinite fun j => eqP (dotP (B j) (B j)) 1)
    (existsVec (A := A × Fin m)
      (.and (.allFinite fun i => statP (up lam) (fun k => up (y i k)) (raised B)
          (fun j => bound (i,j)))
        (eqP (up r) (∑ i, up (p i) * valueP (up lam) (fun k => up (y i k))
          (raised B) (fun j => bound (i,j))))))

@[simp] lemma code_bound (x : I → ℝ) (v : A × Fin m → ℝ) (i : A) :
    code (Sum.elim v x) (fun j => bound (i,j)) = fun j => v (i,j) := by
  funext j; simp [code]

@[simp] lemma graph_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I)
    (B : MatrixP I n m) (r : P I) :
    (graphP lam y p B r).Holds x ↔ Algebraic.Graph (aeval x lam)
      (fun i => vec x (y i)) (fun i => aeval x (p i)) (mat x B) (aeval x r) := by
  simp only [graphP,Formula.Holds,Formula.holds_allFinite,eqP_iff,dotP_eval,map_one,existsVec_iff,
    stat_iff,up_eval,vec_up,raised_eval,code_bound,map_sum,map_mul,value_eval]
  constructor
  · rintro ⟨hu,z,hs,hv⟩
    exact ⟨hu,fun i j => z (i,j),hs,hv⟩
  rintro ⟨hu,z,hs,hv⟩
  exact ⟨hu,fun a => z a.1 a.2,hs,hv⟩

#print axioms graph_iff
end Dictionary.QE

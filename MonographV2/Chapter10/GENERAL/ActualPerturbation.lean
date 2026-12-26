import PerturbedJacobian
namespace MF01.General
open Polynomial
noncomputable section

def reducedCoeff (N : ℕ → P) (k h : ℕ) : P →ₗ[ℝ] ℝ :=
  lcoeff ℝ h - (if h = 0 then lcoeff ℝ 0 else 0) -
    ∑ j ∈ Finset.range (k+2), (N j).coeff h • lcoeff ℝ (2^j)

lemma reducedCoeff_apply (N : ℕ→P) (k h : ℕ) (hh : h ≠ 0) (W : P) :
    reducedCoeff N k h W = (reduction N k W).coeff h := by
  unfold reducedCoeff reduction
  simp only [hh,ite_false,sub_zero,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    lcoeff_apply,smul_eq_mul,coeff_sub,coeff_C,finsetSum_coeff,coeff_C_mul]
  simp
  congr 1
  funext j
  exact mul_comm _ _

def readTri (N : ℕ→P) (k : ℕ) (g u v : ℝ) : P →ₗ[ℝ] (Fin 3→ℝ) :=
  let r0 := reducedCoeff N k (2^k+2)
  let r1 := reducedCoeff N k (2^k+1) - g • r0
  let r2 := reducedCoeff N k 3 - u • r0 - v • r1
  LinearMap.pi ![r0,r1,r2]

lemma readTri_square (N : ℕ→P) (k : ℕ) (g u v : ℝ) (W : P) :
    readTri N k g u v (W^2) = triTarget g u v (phi N k W) := by
  funext i
  fin_cases i <;> simp [readTri,reducedCoeff_apply,triTarget,phi]

lemma vector_expand (N Z : P) (a b c : ℝ) :
    vector N Z a b c ^ 2 = vector N 0 a b c ^ 2 +
      a • (C 2*(N*Z)) + b • (C 2*(X^2*Z)) + c • (C 2*(X*Z)) + Z^2 := by
  unfold vector
  simp only [add_zero,smul_eq_C_mul,map_ofNat]
  ring

def sliceLinear (N : ℕ→P) (k : ℕ) (Z : P) : Matrix (Fin 3) (Fin 3) ℝ :=
  let n := N k
  let r := readTri N k (n.coeff (2^k-1)) (third N k (n*X^2)) (third N k (n*X))
  fun i j => r (![C 2*(n*Z),C 2*(X^2*Z),C 2*(X*Z)] j) i

/-- This identity holds with every lower flag coefficient Z, even when Z
is not fixed at zero. Its affine perturbation is explicit in the true reduction. -/
theorem actual_affine_slice (N : ℕ→P) (k:ℕ) (hk:2≤k) (hdegree:∀ j≤k,(N j).natDegree=2^j)
  (hmonic:(N k).Monic) (h1:N 1=X^2) (h2:N 2=X^4) (Z:P) (x:Fin 3→ℝ) :
    let d := 2^k
    let M := N (k+1)
    let n := N k
    let l := third N k
    let A := (n^2).coeff (d+2)-M.coeff (d+2)
    let B := (n^2).coeff (d+1)-M.coeff (d+1)-n.coeff (d-1)*A
    let Cc := l (n^2)-l (n*X^2)*A-l (n*X)*B
    let r := readTri N k (n.coeff (d-1)) (l (n*X^2)) (l (n*X))
    triTarget (n.coeff (d-1)) (l (n*X^2)) (l (n*X)) (phi N k (vector n Z (x 0) (x 1) (x 2))) =
      fun i => MvPolynomial.eval x (affineQuadrics A B Cc (sliceLinear N k Z) (r (Z^2)) i) := by
  dsimp only
  rw [← readTri_square, vector_expand]
  simp only [map_add,map_smul]
  rw [readTri_square,actual_quadratic_slice N k hk hdegree hmonic h1 h2]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [affineQuadrics,quadrics,sliceLinear] <;> ring

#print axioms actual_affine_slice
end
end MF01.General

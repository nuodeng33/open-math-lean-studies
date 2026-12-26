import ZeroCover
namespace MF01.General
open Polynomial
noncomputable section
variable {P₀ : Type*}

def trueA (N : ℕ→P) (k:ℕ) : ℝ :=
  (N k ^ 2).coeff (2^k+2) - (N (k+1)).coeff (2^k+2)

def trueB (N : ℕ→P) (k:ℕ) : ℝ :=
  (N k ^ 2).coeff (2^k+1) - (N (k+1)).coeff (2^k+1) - (N k).coeff (2^k-1)*trueA N k

def trueC (N : ℕ→P) (k:ℕ) : ℝ :=
  third N k (N k^2) - third N k (N k*X^2)*trueA N k - third N k (N k*X)*trueB N k

def trueFamily (N:P₀→ℕ→P) (Z:P₀→P) (k:ℕ) : AffineFamily P₀ where
  A p := trueA (N p) k
  B p := trueB (N p) k
  Cc p := trueC (N p) k
  L p := sliceLinear (N p) k (Z p)
  v p := readTri (N p) k ((N p k).coeff (2^k-1)) (third (N p) k (N p k*X^2)) (third (N p) k (N p k*X)) (Z p^2)

theorem trueFamily_value (N:P₀→ℕ→P) (Z:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p, ∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4) (p:P₀) (x:R3) :
    (trueFamily N Z k).value (p,x) =
      triTarget ((N p k).coeff (2^k-1)) (third (N p) k (N p k*X^2)) (third (N p) k (N p k*X))
        (phi (N p) k (vector (N p k) (Z p) (x 0) (x 1) (x 2))) :=
  (actual_affine_slice (N p) k hk (hd p) (hm p) (h1 p) (h2 p) (Z p) x).symm

theorem high_actual (N:P₀→ℕ→P) (Z:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p, ∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4)
    (hZ:∀ p,(Z p).natDegree≤2^k/2) (p:P₀) (x:R3) :
    (trueFamily N Z k).value (p,x) 0 =
      x 0*(2*x 1 + trueA (N p) k*x 0 + 2*(N p k*Z p).coeff (2^k+2)) ∧
    (trueFamily N Z k).value (p,x) 1 =
      x 0*(2*x 2 + trueB (N p) k*x 0 +
       2*((N p k*Z p).coeff (2^k+1)-(N p k).coeff (2^k-1)*(N p k*Z p).coeff (2^k+2))) := by
  have h4 : 4≤(2:ℕ)^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨H0,H1⟩ := high_triangular (N p k) (N p (k+1)) (Z p) (2^k) h4 (hm p) (hd p k le_rfl) (hZ p) (x 0) (x 1) (x 2)
  have r0 := high_reduction (N p) k (hd p) (vector (N p k) (Z p) (x 0) (x 1) (x 2)^2) (h := 2^k+2) (by omega)
  have r1 := high_reduction (N p) k (hd p) (vector (N p k) (Z p) (x 0) (x 1) (x 2)^2) (h := 2^k+1) (by omega)
  rw [trueFamily_value N Z k hk hd hm h1 h2]
  constructor
  · simp [triTarget,phi,r0,H0,trueA]
    ring
  · simp [triTarget,phi,r0,r1,H0,H1,trueA,trueB]
    ring

theorem trueFamily_highShape (N:P₀→ℕ→P) (Z:P₀→P) (k:ℕ) (hk:2≤k)
    (hd:∀ p, ∀ j≤k,(N p j).natDegree=2^j) (hm:∀ p,(N p k).Monic)
    (h1:∀ p,N p 1=X^2) (h2:∀ p,N p 2=X^4) (hZ:∀ p,(Z p).natDegree≤2^k/2) :
    (trueFamily N Z k).HighShape := by
  intro p x
  have H := high_actual N Z k hk hd hm h1 h2 hZ p
  have hzero := H 0
  have hone := H ![1,0,0]
  let F := trueFamily N Z k
  have vz0 : F.v p 0=0 := by
    simpa [F,AffineFamily.value,evalVec,affineQuadrics,quadrics] using hzero.1
  have vz1 : F.v p 1=0 := by
    simpa [F,AffineFamily.value,evalVec,affineQuadrics,quadrics] using hzero.2
  have hl0 : F.L p 0 0 = 2*(N p k*Z p).coeff (2^k+2) := by
    have he : F.A p+F.L p 0 0+F.v p 0 = trueA (N p) k+2*(N p k*Z p).coeff (2^k+2) := by
      simpa [F,AffineFamily.value,evalVec,affineQuadrics,quadrics] using hone.1
    have hA : F.A p=trueA (N p) k := rfl
    linarith
  have hl1 : F.L p 1 0 = 2*((N p k*Z p).coeff (2^k+1)-(N p k).coeff (2^k-1)*(N p k*Z p).coeff (2^k+2)) := by
    have he : F.B p+F.L p 1 0+F.v p 1 = trueB (N p) k+
      2*((N p k*Z p).coeff (2^k+1)-(N p k).coeff (2^k-1)*(N p k*Z p).coeff (2^k+2)) := by
      simpa [F,AffineFamily.value,evalVec,affineQuadrics,quadrics] using hone.2
    have hB : F.B p=trueB (N p) k := rfl
    linarith
  change F.value (p,x) 0 = _ ∧ F.value (p,x) 1 = _
  rw [show (trueFamily N Z k).L p 0 0 = _ from hl0,show (trueFamily N Z k).L p 1 0 = _ from hl1]
  exact H x

#print axioms trueFamily_value
#print axioms trueFamily_highShape
end
end MF01.General

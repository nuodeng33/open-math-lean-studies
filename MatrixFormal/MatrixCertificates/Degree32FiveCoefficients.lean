import MatrixCertificates.MultiplicationRank32Membership

/-! Five coefficients of the centered monic degree-32 product20 wire can be
prescribed independently over the reals. The prefix spans the registers
C = X⁸ + X³ and D = (X⁴ + 1) C. The final two products and readout give
D (C (D + i C + j X⁴ + k) + m X⁴ + n). -/
namespace MultiplicationBudget.Degree32FiveCoefficients

open Polynomial Rank32
noncomputable section

/-- The five-coefficient expression occurring in the reflection contraction. -/
def discriminant (p24 p16 p23 p15 p7 : ℝ) : ℝ :=
  (p15 - p24 * p23)^2 + 2 * p7 * p23 - p16 * p23^2

/-- Substitution of the contracted coefficient formulas gives a square. -/
theorem contracted_discriminant (a b A B l : ℝ) :
    discriminant (a + 2*b + A) (b^2 + 2*a*b + A*(a+b) + B) (2*l)
      (l*(2*(a+b)+A)) (l*(2*a*b+A*a+B)) = (l*A)^2 := by
  unfold discriminant
  ring

private def weights (i j k m n : ℝ) (s : Fin 35) : ℝ :=
  match s.val with
  | 2 => -1/2 | 3 => 1 | 4 => 1/2 | 5 => -1
  | 9 => 1/4 | 10 => 1 | 12 => 1/4 | 13 => 1
  | 15 => (1+i)/4 | 16 => 1+i+j | 17 => 1+i
  | 19 => 1/4 | 20 => 1 | 21 => 1
  | 23 => k/4 | 24 => k+m | 25 => k
  | 29 => n/4 | 30 => n | 31 => n | 32 => n | 34 => 1
  | _ => 0

private def actual (i j k m n : ℝ) : ℝ[X] :=
  wire .product20 (fun s => C (weights i j k m n s)) X

private theorem actual_factorization (i j k m n : ℝ) :
    let c : ℝ[X] := X^8 + X^3
    let d := (X^4 + 1) * c
    actual i j k m n = d * (c * (d + C i * c + C j * X^4 + C k) + C m * X^4 + C n) := by
  apply Polynomial.funext
  intro x
  simp only [actual, wire, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one]
  norm_num [weights]
  ring

/-- Sparse expansion of the fixed-prefix family, in descending degree. -/
private def expanded (i j k m n : ℝ) : ℝ[X] :=
    C (1 : ℝ)*X^32 +
    C (2+i)*X^28 +
    C (3)*X^27 +
    C (1+i+j)*X^24 +
    C (6+3*i)*X^23 +
    C (3)*X^22 +
    C (j+k)*X^20 +
    C (3+3*i+2*j)*X^19 +
    C (6+3*i)*X^18 +
    C (1)*X^17 +
    C (k+m)*X^16 +
    C (2*j+2*k)*X^15 +
    C (3+3*i+j)*X^14 +
    C (2+i)*X^13 +
    C (m+n)*X^12 +
    C (2*k+m)*X^11 +
    C (j+k)*X^10 +
    C (1+i)*X^9 +
    C (n)*X^8 +
    C (m+n)*X^7 +
    C (k)*X^6 +
    C (n)*X^3

private theorem actual_expanded (i j k m n : ℝ) :
    actual i j k m n = expanded i j k m n := by
  rw [actual_factorization]
  apply Polynomial.funext
  intro x
  simp only [expanded, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one]
  ring

private theorem family_coefficients (i j k m n : ℝ) :
    let p := actual i j k m n
    p.coeff 32 = 1 ∧ p.coeff 31 = 0 ∧
    p.coeff 23 = 6 + 3*i ∧ p.coeff 24=1+i+j ∧ p.coeff 15=2*j+2*k ∧
    p.coeff 16=k+m ∧ p.coeff 7=m+n := by
  dsimp only
  rw [actual_expanded]
  simp only [expanded,coeff_add,coeff_C_mul_X_pow]
  norm_num


/-- Every real five-tuple occurs at degrees 23, 24, 15, 16 and 7 in an
actual six-product B wire of degree 32 with leading coefficient one and
degree-31 coefficient zero. -/
theorem product20_five_coefficients (v23 v24 v15 v16 v7 : ℝ) :
    ∃ z : Fin 35 → ℝ, let p := wire .product20 (fun i => C (z i)) X
      Computes (inputs ℝ) 6 p ∧ p.natDegree = 32 ∧ p.Monic ∧ p.coeff 31 = 0 ∧
      p.coeff 23 = v23 ∧ p.coeff 24 = v24 ∧ p.coeff 15 = v15 ∧
      p.coeff 16 = v16 ∧ p.coeff 7 = v7 := by
  let i := (v23 - 6)/3
  let j := v24 - 1 - i
  let k := v15/2 - j
  let m := v16 - k
  let n := v7 - m
  obtain ⟨top, centered, h23, h24, h15, h16, h7⟩ := family_coefficients i j k m n
  have size : (actual i j k m n).natDegree ≤ 32 := wire_degree .product20 _
  have top_ne : (actual i j k m n).coeff 32 ≠ 0 := by rw [top]; exact one_ne_zero
  have e23 : 6 + 3*i = v23 := by dsimp [i]; ring
  have e24 : 1 + i + j = v24 := by dsimp [j]; ring
  have e15 : 2*j + 2*k = v15 := by dsimp [k]; ring
  have e16 : k + m = v16 := by dsimp [m]; ring
  have e7 : m + n = v7 := by dsimp [n]; ring
  exact ⟨weights i j k m n, wire_computes .product20 _,
    natDegree_eq_of_le_of_coeff_ne_zero size top_ne,
    monic_of_natDegree_le_of_coeff_eq_one 32 size top, centered,
    h23.trans e23, h24.trans e24, h15.trans e15, h16.trans e16, h7.trans e7⟩

/-- The five-coefficient discriminant on actual B wires takes the values
36 + 12 n, including -12 at n = -4. -/
theorem product20_discriminant (n : ℝ) :
    ∃ z : Fin 35 → ℝ, let p := wire .product20 (fun i => C (z i)) X
      p.natDegree = 32 ∧ p.Monic ∧ p.coeff 31 = 0 ∧
      discriminant (p.coeff 24) (p.coeff 16) (p.coeff 23) (p.coeff 15) (p.coeff 7) =
        36 + 12*n := by
  obtain ⟨z, _, size, monic, centered, h23, h24, h15, h16, h7⟩ :=
    product20_five_coefficients 6 1 0 0 n
  refine ⟨z, size, monic, centered, ?_⟩
  rw [h24, h16, h23, h15, h7]
  unfold discriminant
  ring

#print axioms contracted_discriminant
#print axioms product20_five_coefficients
#print axioms product20_discriminant

end
end MultiplicationBudget.Degree32FiveCoefficients

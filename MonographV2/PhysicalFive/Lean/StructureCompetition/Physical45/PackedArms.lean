module

public import StructureCompetition.Physical45.PackedLayers

/-! Explicit rows of both arm polynomials at the nilpotent table. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Polynomial Marks45
open scoped Polynomial

variable (w : Eleven) (d : Thirteen)

lemma packedH :
    H X (X^12) w =
    C (1)*X^2 + C (w 0)*X^13 +
    C (w 3)*X^25 + C (w 6)*X^36 := by
  simp only [H,map_one]
  ring

def rowH (w : Eleven) (i : ℕ) :=
  (1)*(if i = 2 then 1 else 0) + (w 0)*(if i = 13 then 1 else 0) +
    (w 3)*(if i = 25 then 1 else 0) + (w 6)*(if i = 36 then 1 else 0)

lemma rowH_eq (i : ℕ) : (H X (X^12) w).coeff i = rowH w i := by
  rw [packedH]
  simp only [rowH,coeff_add,coeff_C_mul,coeff_X_pow]

lemma packedT :
    T X (X^12) w =
    C (1)*X^3 + C (w 1)*X^14 +
    C (w 2)*X^13 + C (w 4)*X^26 +
    C (w 5)*X^25 + C (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*X^37 +
    C (w 7)*X^36 := by
  simp only [T,map_one,map_mul,map_add,map_sub,map_ofNat]
  ring

def rowT (w : Eleven) (i : ℕ) :=
  (1)*(if i = 3 then 1 else 0) + (w 1)*(if i = 14 then 1 else 0) +
    (w 2)*(if i = 13 then 1 else 0) + (w 4)*(if i = 26 then 1 else 0) +
    (w 5)*(if i = 25 then 1 else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if i = 37 then 1 else 0) +
    (w 7)*(if i = 36 then 1 else 0)

lemma rowT_eq (i : ℕ) : (T X (X^12) w).coeff i = rowT w i := by
  rw [packedT]
  simp only [rowT,coeff_add,coeff_C_mul,coeff_X_pow]

lemma packedN :
    N X (X^12) w d =
    C (1)*X^2 + C (w 0)*X^13 +
    C (w 3)*X^25 + C (w 6)*X^36 +
    C (d 1)*X^1 + C (d 3)*X^12 +
    C (d 5)*X^24 := by
  simp only [N,shortN,packedH,map_one]
  ring

def rowN (w : Eleven) (d : Thirteen) (i : ℕ) :=
  (1)*(if i = 2 then 1 else 0) + (w 0)*(if i = 13 then 1 else 0) +
    (w 3)*(if i = 25 then 1 else 0) + (w 6)*(if i = 36 then 1 else 0) +
    (d 1)*(if i = 1 then 1 else 0) + (d 3)*(if i = 12 then 1 else 0) +
    (d 5)*(if i = 24 then 1 else 0)

lemma rowN_eq (i : ℕ) : (N X (X^12) w d).coeff i = rowN w d i := by
  rw [packedN]
  simp only [rowN,coeff_add,coeff_C_mul,coeff_X_pow]

def mulN (w : Eleven) (d : Thirteen) (p : ℕ → ℝ) (i : ℕ) :=
  (1)*(if 2 ≤ i then p (i-2) else 0) + (w 0)*(if 13 ≤ i then p (i-13) else 0) +
    (w 3)*(if 25 ≤ i then p (i-25) else 0) + (w 6)*(if 36 ≤ i then p (i-36) else 0) +
    (d 1)*(if 1 ≤ i then p (i-1) else 0) + (d 3)*(if 12 ≤ i then p (i-12) else 0) +
    (d 5)*(if 24 ≤ i then p (i-24) else 0)

lemma mulN_eq (p : ℝ[X]) (i : ℕ) :
    (N X (X^12) w d * p).coeff i = mulN w d p.coeff i := by
  rw [packedN]
  simp only [mulN,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']

lemma packedM :
    M X (X^12) w d =
    C (1)*X^3 + C (w 1)*X^14 +
    C (w 2)*X^13 + C (w 4)*X^26 +
    C (w 5)*X^25 + C (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*X^37 +
    C (w 7)*X^36 + C (1/2*d 2)*X^1 +
    C (1/2*d 4)*X^12 + C (1/2*d 6)*X^24 := by
  simp only [M,shortM,packedT,map_one,map_mul,map_add,map_sub,map_ofNat]
  ring

def rowM (w : Eleven) (d : Thirteen) (i : ℕ) :=
  (1)*(if i = 3 then 1 else 0) + (w 1)*(if i = 14 then 1 else 0) +
    (w 2)*(if i = 13 then 1 else 0) + (w 4)*(if i = 26 then 1 else 0) +
    (w 5)*(if i = 25 then 1 else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if i = 37 then 1 else 0) +
    (w 7)*(if i = 36 then 1 else 0) + (1/2*d 2)*(if i = 1 then 1 else 0) +
    (1/2*d 4)*(if i = 12 then 1 else 0) + (1/2*d 6)*(if i = 24 then 1 else 0)

lemma rowM_eq (i : ℕ) : (M X (X^12) w d).coeff i = rowM w d i := by
  rw [packedM]
  simp only [rowM,coeff_add,coeff_C_mul,coeff_X_pow]

def mulM (w : Eleven) (d : Thirteen) (p : ℕ → ℝ) (i : ℕ) :=
  (1)*(if 3 ≤ i then p (i-3) else 0) + (w 1)*(if 14 ≤ i then p (i-14) else 0) +
    (w 2)*(if 13 ≤ i then p (i-13) else 0) + (w 4)*(if 26 ≤ i then p (i-26) else 0) +
    (w 5)*(if 25 ≤ i then p (i-25) else 0) + (w 6 + w 3*w 1 + w 0*w 4 - 2*w 0*w 3)*(if 37 ≤ i then p (i-37) else 0) +
    (w 7)*(if 36 ≤ i then p (i-36) else 0) + (1/2*d 2)*(if 1 ≤ i then p (i-1) else 0) +
    (1/2*d 4)*(if 12 ≤ i then p (i-12) else 0) + (1/2*d 6)*(if 24 ≤ i then p (i-24) else 0)

lemma mulM_eq (p : ℝ[X]) (i : ℕ) :
    (M X (X^12) w d * p).coeff i = mulM w d p.coeff i := by
  rw [packedM]
  simp only [mulM,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul']

end
end StructureCompetition.Physical45.Radial

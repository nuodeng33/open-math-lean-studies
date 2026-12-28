import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.Away.Basic
import Ch10Closure.GenericFiniteFibers
import Ch10Closure.IsolatedGapModel

/-!
# Chapter 10, §10.11 (pp. 284–286): Exact (F8) Determinants & Unconditional Generic Finite Fibers

1. **Exact (F8) Witness Remainder Determinants mod `1009`** (p. 285):
   - `k = 3, a = 1`: `det = 532 mod 1009`
   - `k = 3, a = 2`: `det = 20 mod 1009`
   - `k = 4, a = 1`: `det = 267 mod 1009`
   - `k = 4, a = 2`: `det = 654 mod 1009`
   Each matrix is computed directly from the (F1)–(F2) and (F8) remainder polynomials in `ZMod 1009`,
   and its exact determinant is kernel-verified via `P * M = L * U`.
2. **Full 54×54 Jacobian Rank & Unconditional Generic Finite Fibers at `44 → 56`** (pp. 284–285):
   - Using dual-number automatic differentiation over `ZMod 1009` linked rigorously to
     `Localization.Away (4 : ℤ)` and `ℝ`, we prove `eval x₀ (jacobianMatrix (ext44to56MvPoly a)).det ≠ 0`
     at the published (F8) witness for BOTH `a = 1` and `a = 2`.
   - Applying `generic_finite_fibers_of_jacobian_det_ne_zero` yields
     `ext44to56_generic_finite_fibers_a1` and `ext44to56_generic_finite_fibers_a2`
     with ZERO `"assume finite fibers"` hypotheses.
-/

namespace Ch10Closure.PromotionFullRank

open Polynomial MvPolynomial Matrix
open Ch10Closure.GenericFiniteFibers
open Ch10Closure.IsolatedGapModel

/-! ## Section 1: Computable `DualMod` (`ZMod 1009[ε]/(ε^2)`) & List Polynomials -/

/-- Dual numbers over `ZMod 1009` for exact first-order automatic differentiation. -/
@[ext]
structure DualMod where
  val : ZMod 1009
  der : ZMod 1009
  deriving DecidableEq

namespace DualMod

instance : Zero DualMod := ⟨⟨0, 0⟩⟩
instance : One DualMod := ⟨⟨1, 0⟩⟩
instance : Add DualMod := ⟨fun x y => ⟨x.val + y.val, x.der + y.der⟩⟩
instance : Sub DualMod := ⟨fun x y => ⟨x.val - y.val, x.der - y.der⟩⟩
instance : Neg DualMod := ⟨fun x => ⟨-x.val, -x.der⟩⟩
instance : Mul DualMod := ⟨fun x y => ⟨x.val * y.val, x.val * y.der + x.der * y.val⟩⟩
instance : NatCast DualMod := ⟨fun n => ⟨(n : ZMod 1009), 0⟩⟩
instance : IntCast DualMod := ⟨fun n => ⟨(n : ZMod 1009), 0⟩⟩

lemma zero_val : (0 : DualMod).val = 0 := rfl
lemma zero_der : (0 : DualMod).der = 0 := rfl
lemma one_val : (1 : DualMod).val = 1 := rfl
lemma one_der : (1 : DualMod).der = 0 := rfl
lemma add_val (x y : DualMod) : (x + y).val = x.val + y.val := rfl
lemma add_der (x y : DualMod) : (x + y).der = x.der + y.der := rfl
lemma sub_val (x y : DualMod) : (x - y).val = x.val - y.val := rfl
lemma sub_der (x y : DualMod) : (x - y).der = x.der - y.der := rfl
lemma neg_val (x : DualMod) : (-x).val = -x.val := rfl
lemma neg_der (x : DualMod) : (-x).der = -x.der := rfl
lemma mul_val (x y : DualMod) : (x * y).val = x.val * y.val := rfl
lemma mul_der (x y : DualMod) : (x * y).der = x.val * y.der + x.der * y.val := rfl
lemma natCast_val (n : ℕ) : (n : DualMod).val = (n : ZMod 1009) := rfl
lemma natCast_der (n : ℕ) : (n : DualMod).der = 0 := rfl
lemma intCast_val (n : ℤ) : (n : DualMod).val = (n : ZMod 1009) := rfl
lemma intCast_der (n : ℤ) : (n : DualMod).der = 0 := rfl

instance : CommRing DualMod where
  add_assoc := fun _ _ _ => by apply DualMod.ext <;> simp only [add_val, add_der] <;> ring
  zero_add := fun _ => by apply DualMod.ext <;> simp only [zero_val, zero_der, add_val, add_der] <;> ring
  add_zero := fun _ => by apply DualMod.ext <;> simp only [zero_val, zero_der, add_val, add_der] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun _ => by apply DualMod.ext <;> simp only [zero_val, zero_der, add_val, add_der, neg_val, neg_der] <;> ring
  add_comm := fun _ _ => by apply DualMod.ext <;> simp only [add_val, add_der] <;> ring
  sub_eq_add_neg := fun _ _ => by apply DualMod.ext <;> simp only [sub_val, sub_der, add_val, add_der, neg_val, neg_der] <;> ring
  mul_assoc := fun _ _ _ => by apply DualMod.ext <;> simp only [mul_val, mul_der] <;> ring
  one_mul := fun _ => by apply DualMod.ext <;> simp only [one_val, one_der, mul_val, mul_der] <;> ring
  mul_one := fun _ => by apply DualMod.ext <;> simp only [one_val, one_der, mul_val, mul_der] <;> ring
  zero_mul := fun _ => by apply DualMod.ext <;> simp only [zero_val, zero_der, mul_val, mul_der] <;> ring
  mul_zero := fun _ => by apply DualMod.ext <;> simp only [zero_val, zero_der, mul_val, mul_der] <;> ring
  left_distrib := fun _ _ _ => by apply DualMod.ext <;> simp only [add_val, add_der, mul_val, mul_der] <;> ring
  right_distrib := fun _ _ _ => by apply DualMod.ext <;> simp only [add_val, add_der, mul_val, mul_der] <;> ring
  mul_comm := fun _ _ => by apply DualMod.ext <;> simp only [mul_val, mul_der] <;> ring
  natCast_zero := by apply DualMod.ext <;> simp [zero_val, zero_der, natCast_val, natCast_der]
  natCast_succ n := by apply DualMod.ext <;> simp [one_val, one_der, add_val, add_der, natCast_val, natCast_der]
  intCast_ofNat n := by apply DualMod.ext <;> simp [natCast_val, natCast_der, intCast_val, intCast_der]
  intCast_negSucc n := by apply DualMod.ext <;> simp [neg_val, neg_der, natCast_val, natCast_der, intCast_val, intCast_der]

end DualMod

/- Computable coefficient-list representation of univariate polynomials over any `[CommRing R]`. -/
section ListPoly

variable {R : Type*} [CommRing R]

def listCoeff (p : List R) (i : ℕ) : R :=
  p.getD i 0

def listAdd : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: listAdd p q

def listScale (c : R) (p : List R) : List R :=
  p.map (c * ·)

def listMul : List R → List R → List R
  | [], _ => []
  | a :: p, q => listAdd (listScale a q) (0 :: listMul p q)

def listMonom (n : ℕ) (c : R) : List R :=
  List.replicate n 0 ++ [c]

noncomputable def toPoly : List R → Polynomial R
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * toPoly p

lemma toPoly_listCoeff (p : List R) (i : ℕ) : (toPoly p).coeff i = listCoeff p i := by
  induction p generalizing i with
  | nil => simp [toPoly, listCoeff]
  | cons a p ih =>
    cases i with
    | zero => simp [toPoly, listCoeff]
    | succ k => simp [toPoly, listCoeff, ih]

lemma toPoly_listAdd (p q : List R) : toPoly (listAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [listAdd, toPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [listAdd, toPoly]
    | cons b q =>
      simp only [listAdd, toPoly, ih, map_add, mul_add]
      ring

lemma toPoly_listScale (c : R) (p : List R) : toPoly (listScale c p) = Polynomial.C c * toPoly p := by
  induction p with
  | nil => simp [listScale, toPoly]
  | cons a p ih =>
    simp only [listScale, List.map_cons, toPoly, map_mul, mul_add]
    change Polynomial.C c * Polynomial.C a + Polynomial.X * toPoly (listScale c p) =
      Polynomial.C c * Polynomial.C a + Polynomial.C c * (Polynomial.X * toPoly p)
    rw [ih]; ring

lemma toPoly_listMul (p q : List R) : toPoly (listMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [listMul, toPoly]
  | cons a p ih =>
    simp only [listMul, toPoly_listAdd, toPoly_listScale, toPoly, map_zero, zero_add, ih]
    ring

lemma toPoly_listMonom (n : ℕ) (c : R) : toPoly (listMonom n c) = Polynomial.C c * Polynomial.X ^ n := by
  induction n with
  | zero => simp [listMonom, toPoly]
  | succ k ih =>
    simp only [listMonom, List.replicate_succ, List.cons_append, toPoly, map_zero, zero_add] at ih ⊢
    rw [ih]
    ring

end ListPoly

/-! ## Section 2: Exact (F8) Witness Remainder Determinants mod `1009` (p. 285) -/

/-- Exact polynomial remainder modulo a monic degree-12 polynomial over `ZMod 1009`. -/
def listTrim (p : List (ZMod 1009)) : List (ZMod 1009) :=
  (p.reverse.dropWhile (· == 0)).reverse

def listSubShift (p d : List (ZMod 1009)) (shift : ℕ) (c : ZMod 1009) : List (ZMod 1009) :=
  listAdd p (List.replicate shift 0 ++ listScale (-c) d)

def listRemStep (d : List (ZMod 1009)) : ℕ → List (ZMod 1009) → List (ZMod 1009)
  | 0, p => p
  | fuel + 1, p =>
    let p' := listTrim p
    if p'.length ≥ d.length ∧ d.length > 0 then
      let shift := p'.length - d.length
      let c := p'.getD (p'.length - 1) 0
      listRemStep d fuel (listSubShift p' d shift c)
    else p'

def listRemMod1009 (p d : List (ZMod 1009)) : List (ZMod 1009) :=
  listRemStep d (p.length + 1) p

def f8MatrixComp (k : ℕ) (invK aVal : ZMod 1009) : List (List (ZMod 1009)) :=
  let n : ℕ := 12 * k - 4
  let z : ZMod 1009 := 1
  let u : ZMod 1009 := (k : ZMod 1009) * z + ((k - 1 : ℕ) : ZMod 1009) * (z ^ 2 + aVal)
  let d : ZMod 1009 := -((k + 1 : ℕ) : ZMod 1009) * z - (k : ZMod 1009) * (z ^ 2 + aVal)
  let g : ZMod 1009 := z + ((k - 1 : ℕ) : ZMod 1009) * d + (k : ZMod 1009)
  let w : ZMod 1009 := u + (g - z - ((k - 1 : ℕ) : ZMod 1009) * d) * invK
  let H : List (ZMod 1009) := [0, 0, 0, w, 0, 1, u, 0, 1]
  let L : List (ZMod 1009) := [0, -1, d, 0, 1]
  let T : List (ZMod 1009) := listMul H L
  let D : List (ZMod 1009) := listAdd (listAdd T H) [1, 1, 2, 0, 1]
  let Q : List (ZMod 1009) :=
    listAdd (listAdd (listAdd (listAdd (listMonom n 1) (listMonom (n - 2) z))
      (listMonom (n - 3) 1)) (listMonom (n - 5) g))
      [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]
  let TH : List (ZMod 1009) := listMul T H
  let baseCols : List (List (ZMod 1009)) :=
    [[1], [0, 1], [0, 0, 1], [0, 0, 0, 0, 1], H, TH] ++
      (if k == 4 then [listMul T T] else []) ++
      [Q, listMul Q [0, 1], listMul Q [0, 0, 1], listMul Q [0, 0, 0, 0, 1], listMul Q H]
  baseCols.map (fun col => listRemMod1009 col D)

def f8Matrix3 (aVal : ZMod 1009) : Matrix (Fin 11) (Fin 11) (ZMod 1009) :=
  let cols := f8MatrixComp 3 673 aVal
  Matrix.of fun i j => listCoeff (cols.getD j.val []) i.val

def f8Matrix4 (aVal : ZMod 1009) : Matrix (Fin 12) (Fin 12) (ZMod 1009) :=
  let cols := f8MatrixComp 4 757 aVal
  Matrix.of fun i j => listCoeff (cols.getD j.val []) i.val

/-- Helper: extract matrix from array-of-arrays over `ZMod 1009`. -/
def matOfArr {n : ℕ} (arr : Array (Array (ZMod 1009))) : Matrix (Fin n) (Fin n) (ZMod 1009) :=
  Matrix.of fun i j => (arr.getD i.val #[]).getD j.val 0

private def f8L_k3_a1_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 883, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 127, 600, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 381, 294, 1, 0, 0, 0],
  #[0, 0, 0, 0, 883, 504, 54, 696, 1, 0, 0],
  #[0, 0, 0, 0, 0, 927, 412, 202, 621, 1, 0],
  #[0, 0, 0, 0, 0, 694, 527, 960, 333, 806, 1]
]
private def f8U_k3_a1_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 170, 343, 383, 159, 729, 68],
  #[0, 1, 0, 0, 0, 172, 167, 726, 542, 3, 236],
  #[0, 0, 1, 0, 0, 359, 41, 933, 35, 891, 541],
  #[0, 0, 0, 1, 0, 871, 292, 636, 983, 223, 73],
  #[0, 0, 0, 0, 8, 364, 290, 78, 187, 886, 40],
  #[0, 0, 0, 0, 0, 252, 450, 43, 538, 792, 624],
  #[0, 0, 0, 0, 0, 0, 508, 123, 797, 678, 571],
  #[0, 0, 0, 0, 0, 0, 0, 105, 720, 754, 921],
  #[0, 0, 0, 0, 0, 0, 0, 0, 627, 520, 404],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 272, 701],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 600]
]
private def f8L_k3_a1 : Matrix (Fin 11) (Fin 11) (ZMod 1009) := matOfArr f8L_k3_a1_arr
private def f8U_k3_a1 : Matrix (Fin 11) (Fin 11) (ZMod 1009) := matOfArr f8U_k3_a1_arr
private def f8Perm_k3_a1 : Equiv.Perm (Fin 11) := Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩

/-- Exact (F8) witness determinant for `k = 3, a = 1`: `532 mod 1009` (p. 285). -/
theorem f8_det_k3_a1 : (f8Matrix3 1).det = (532 : ZMod 1009) := by
  have hLU : (f8Matrix3 1).submatrix f8Perm_k3_a1 id = f8L_k3_a1 * f8U_k3_a1 := by
    ext i j
    change listCoeff ((f8MatrixComp 3 673 1).getD j.val []) (f8Perm_k3_a1 i).val =
      ∑ r : Fin 11, ((f8L_k3_a1_arr.getD i.val #[]).getD r.val 0) * ((f8U_k3_a1_arr.getD r.val #[]).getD j.val 0)
    revert i j
    decide +kernel
  have hL_tri : f8L_k3_a1.IsLowerTriangular := by
    intro i j hij
    change (f8L_k3_a1_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hU_tri : f8U_k3_a1.IsUpperTriangular := by
    intro i j hij
    change (f8U_k3_a1_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hdetL : f8L_k3_a1.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular f8L_k3_a1 hL_tri]
    decide +kernel
  have hdetU : f8U_k3_a1.det = (-1 : ZMod 1009) * 532 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide +kernel
  have hsign : (Equiv.Perm.sign f8Perm_k3_a1 : ZMod 1009) = (-1 : ZMod 1009) := by
    decide +kernel
  have hperm := congrArg Matrix.det hLU
  rw [Matrix.det_permute, Matrix.det_mul, hdetL, hdetU, hsign] at hperm
  simpa using hperm

private def f8L_k3_a2_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 101, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 909, 524, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 49, 927, 1, 0, 0, 0],
  #[0, 0, 0, 0, 101, 136, 314, 869, 1, 0, 0],
  #[0, 0, 0, 0, 0, 986, 715, 433, 517, 1, 0],
  #[0, 0, 0, 0, 0, 711, 375, 231, 928, 314, 1]
]
private def f8U_k3_a2_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 286, 345, 101, 974, 52, 814],
  #[0, 1, 0, 0, 0, 288, 11, 446, 66, 651, 988],
  #[0, 0, 1, 0, 0, 596, 442, 213, 376, 668, 599],
  #[0, 0, 0, 1, 0, 508, 529, 477, 758, 853, 704],
  #[0, 0, 0, 0, 10, 858, 377, 443, 872, 775, 312],
  #[0, 0, 0, 0, 0, 737, 146, 270, 667, 299, 627],
  #[0, 0, 0, 0, 0, 0, 178, 373, 369, 113, 914],
  #[0, 0, 0, 0, 0, 0, 0, 640, 702, 748, 535],
  #[0, 0, 0, 0, 0, 0, 0, 0, 846, 983, 341],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 306, 319],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 663]
]
private def f8L_k3_a2 : Matrix (Fin 11) (Fin 11) (ZMod 1009) := matOfArr f8L_k3_a2_arr
private def f8U_k3_a2 : Matrix (Fin 11) (Fin 11) (ZMod 1009) := matOfArr f8U_k3_a2_arr
private def f8Perm_k3_a2 : Equiv.Perm (Fin 11) := Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩

/-- Exact (F8) witness determinant for `k = 3, a = 2`: `20 mod 1009` (p. 285). -/
theorem f8_det_k3_a2 : (f8Matrix3 2).det = (20 : ZMod 1009) := by
  have hLU : (f8Matrix3 2).submatrix f8Perm_k3_a2 id = f8L_k3_a2 * f8U_k3_a2 := by
    ext i j
    change listCoeff ((f8MatrixComp 3 673 2).getD j.val []) (f8Perm_k3_a2 i).val =
      ∑ r : Fin 11, ((f8L_k3_a2_arr.getD i.val #[]).getD r.val 0) * ((f8U_k3_a2_arr.getD r.val #[]).getD j.val 0)
    revert i j
    decide +kernel
  have hL_tri : f8L_k3_a2.IsLowerTriangular := by
    intro i j hij
    change (f8L_k3_a2_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hU_tri : f8U_k3_a2.IsUpperTriangular := by
    intro i j hij
    change (f8U_k3_a2_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hdetL : f8L_k3_a2.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular f8L_k3_a2 hL_tri]
    decide +kernel
  have hdetU : f8U_k3_a2.det = (-1 : ZMod 1009) * 20 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide +kernel
  have hsign : (Equiv.Perm.sign f8Perm_k3_a2 : ZMod 1009) = (-1 : ZMod 1009) := by
    decide +kernel
  have hperm := congrArg Matrix.det hLU
  rw [Matrix.det_permute, Matrix.det_mul, hdetL, hdetU, hsign] at hperm
  simpa using hperm

private def f8L_k4_a1_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 367, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 643, 423, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 664, 503, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 367, 417, 261, 467, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 80, 969, 979, 467, 1, 0, 0],
  #[0, 0, 0, 0, 0, 12, 524, 692, 751, 522, 1, 0],
  #[0, 0, 0, 0, 0, 284, 309, 768, 715, 183, 525, 1]
]
private def f8U_k4_a1_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 299, 710, 918, 363, 15, 827, 443],
  #[0, 1, 0, 0, 0, 301, 709, 676, 272, 378, 990, 748],
  #[0, 0, 1, 0, 0, 623, 389, 683, 393, 302, 823, 1005],
  #[0, 0, 0, 1, 0, 95, 941, 994, 38, 490, 888, 416],
  #[0, 0, 0, 0, 11, 278, 735, 641, 640, 558, 720, 410],
  #[0, 0, 0, 0, 0, 14, 703, 51, 115, 976, 674, 219],
  #[0, 0, 0, 0, 0, 0, 879, 329, 380, 276, 538, 609],
  #[0, 0, 0, 0, 0, 0, 0, 810, 769, 389, 808, 144],
  #[0, 0, 0, 0, 0, 0, 0, 0, 443, 203, 800, 117],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 136, 65, 310],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 877, 408],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 229]
]
private def f8L_k4_a1 : Matrix (Fin 12) (Fin 12) (ZMod 1009) := matOfArr f8L_k4_a1_arr
private def f8U_k4_a1 : Matrix (Fin 12) (Fin 12) (ZMod 1009) := matOfArr f8U_k4_a1_arr
private def f8Perm_k4_a1 : Equiv.Perm (Fin 12) := Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩

/-- Exact (F8) witness determinant for `k = 4, a = 1`: `267 mod 1009` (p. 285). -/
theorem f8_det_k4_a1 : (f8Matrix4 1).det = (267 : ZMod 1009) := by
  have hLU : (f8Matrix4 1).submatrix f8Perm_k4_a1 id = f8L_k4_a1 * f8U_k4_a1 := by
    ext i j
    change listCoeff ((f8MatrixComp 4 757 1).getD j.val []) (f8Perm_k4_a1 i).val =
      ∑ r : Fin 12, ((f8L_k4_a1_arr.getD i.val #[]).getD r.val 0) * ((f8U_k4_a1_arr.getD r.val #[]).getD j.val 0)
    revert i j
    decide +kernel
  have hL_tri : f8L_k4_a1.IsLowerTriangular := by
    intro i j hij
    change (f8L_k4_a1_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hU_tri : f8U_k4_a1.IsUpperTriangular := by
    intro i j hij
    change (f8U_k4_a1_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hdetL : f8L_k4_a1.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular f8L_k4_a1 hL_tri]
    decide +kernel
  have hdetU : f8U_k4_a1.det = (-1 : ZMod 1009) * 267 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide +kernel
  have hsign : (Equiv.Perm.sign f8Perm_k4_a1 : ZMod 1009) = (-1 : ZMod 1009) := by
    decide +kernel
  have hperm := congrArg Matrix.det hLU
  rw [Matrix.det_permute, Matrix.det_mul, hdetL, hdetU, hsign] at hperm
  simpa using hperm

private def f8L_k4_a2_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 937, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 73, 2, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 824, 939, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 937, 339, 465, 29, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 943, 772, 117, 282, 1, 0, 0],
  #[0, 0, 0, 0, 0, 9, 944, 215, 311, 706, 1, 0],
  #[0, 0, 0, 0, 0, 414, 143, 478, 588, 205, 566, 1]
]
private def f8U_k4_a2_arr : Array (Array (ZMod 1009)) := #[
  #[1, 0, 0, 0, 0, 510, 499, 816, 508, 486, 984, 372],
  #[0, 1, 0, 0, 0, 512, 498, 867, 315, 994, 839, 185],
  #[0, 0, 1, 0, 0, 43, 969, 425, 874, 278, 291, 999],
  #[0, 0, 0, 1, 0, 508, 534, 561, 750, 210, 591, 481],
  #[0, 0, 0, 0, 14, 97, 916, 291, 474, 615, 354, 776],
  #[0, 0, 0, 0, 0, 497, 59, 1005, 58, 478, 616, 829],
  #[0, 0, 0, 0, 0, 0, 620, 22, 872, 577, 138, 700],
  #[0, 0, 0, 0, 0, 0, 0, 380, 143, 239, 785, 314],
  #[0, 0, 0, 0, 0, 0, 0, 0, 186, 558, 912, 941],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 959, 982, 809],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 959],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 935]
]
private def f8L_k4_a2 : Matrix (Fin 12) (Fin 12) (ZMod 1009) := matOfArr f8L_k4_a2_arr
private def f8U_k4_a2 : Matrix (Fin 12) (Fin 12) (ZMod 1009) := matOfArr f8U_k4_a2_arr
private def f8Perm_k4_a2 : Equiv.Perm (Fin 12) := Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩

/-- Exact (F8) witness determinant for `k = 4, a = 2`: `654 mod 1009` (p. 285). -/
theorem f8_det_k4_a2 : (f8Matrix4 2).det = (654 : ZMod 1009) := by
  have hLU : (f8Matrix4 2).submatrix f8Perm_k4_a2 id = f8L_k4_a2 * f8U_k4_a2 := by
    ext i j
    change listCoeff ((f8MatrixComp 4 757 2).getD j.val []) (f8Perm_k4_a2 i).val =
      ∑ r : Fin 12, ((f8L_k4_a2_arr.getD i.val #[]).getD r.val 0) * ((f8U_k4_a2_arr.getD r.val #[]).getD j.val 0)
    revert i j
    decide +kernel
  have hL_tri : f8L_k4_a2.IsLowerTriangular := by
    intro i j hij
    change (f8L_k4_a2_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hU_tri : f8U_k4_a2.IsUpperTriangular := by
    intro i j hij
    change (f8U_k4_a2_arr.getD i.val #[]).getD j.val 0 = 0
    revert i j hij
    decide +kernel
  have hdetL : f8L_k4_a2.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular f8L_k4_a2 hL_tri]
    decide +kernel
  have hdetU : f8U_k4_a2.det = (-1 : ZMod 1009) * 654 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    decide +kernel
  have hsign : (Equiv.Perm.sign f8Perm_k4_a2 : ZMod 1009) = (-1 : ZMod 1009) := by
    decide +kernel
  have hperm := congrArg Matrix.det hLU
  rw [Matrix.det_permute, Matrix.det_mul, hdetL, hdetU, hsign] at hperm
  simpa using hperm


/-! ## Section 3: Exact 54×54 Jacobian Rank & Unconditional Generic Finite Fibers (`44 → 56`) -/

/-- `S4 = ℤ[1/4]` via `Localization.Away (4 : ℤ)`. -/
abbrev S4 := Localization.Away (4 : ℤ)

/-- Canonical injective ring homomorphism `ℤ[1/4] →+* ℝ`. -/
noncomputable def toReal4 : S4 →+* ℝ :=
  IsLocalization.Away.lift (4 : ℤ) (show IsUnit ((Int.castRingHom ℝ) 4) by norm_num)

lemma toReal4_algebraMap (z : ℤ) : toReal4 (algebraMap ℤ S4 z) = (z : ℝ) := by
  simp [toReal4]

lemma toReal4_invSelf : toReal4 (IsLocalization.Away.invSelf (4 : ℤ)) = (4 : ℝ)⁻¹ := by
  have h1 : IsLocalization.Away.invSelf (4 : ℤ) * algebraMap ℤ S4 4 = 1 := by
    rw [mul_comm]
    simpa [IsLocalization.Away.invSelf] using
      (IsLocalization.mk'_spec' S4 (1 : ℤ) ⟨(4 : ℤ), Submonoid.mem_powers 4⟩)
  have h2 := congrArg toReal4 h1
  rw [map_mul, map_one, toReal4_algebraMap] at h2
  exact eq_inv_of_mul_eq_one_left (by simpa using h2)

lemma toReal4_injective : Function.Injective toReal4 := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (4 : ℤ)) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (4 : ℤ)) y
  have hs0 : (s.1 : ℝ) ≠ 0 := by
    obtain ⟨k, hk⟩ := s.2
    rw [← hk]; push_cast; positivity
  have ht0 : (t.1 : ℝ) ≠ 0 := by
    obtain ⟨k, hk⟩ := t.2
    rw [← hk]; push_cast; positivity
  have hmul : toReal4 (IsLocalization.mk' S4 a s) * (s.1 : ℝ) * (t.1 : ℝ) =
      toReal4 (IsLocalization.mk' S4 b t) * (s.1 : ℝ) * (t.1 : ℝ) := by
    rw [hxy]
  have hL : toReal4 (IsLocalization.mk' S4 a s) * (s.1 : ℝ) = (a : ℝ) := by
    rw [← toReal4_algebraMap s.1, ← map_mul, mul_comm, IsLocalization.mk'_spec', toReal4_algebraMap]
  have hR : toReal4 (IsLocalization.mk' S4 b t) * (t.1 : ℝ) = (b : ℝ) := by
    rw [← toReal4_algebraMap t.1, ← map_mul, mul_comm, IsLocalization.mk'_spec', toReal4_algebraMap]
  have heqR : (a : ℝ) * (t.1 : ℝ) = (b : ℝ) * (s.1 : ℝ) := by
    have h1 : toReal4 (IsLocalization.mk' S4 a s) * (s.1 : ℝ) * (t.1 : ℝ) = (a : ℝ) * (t.1 : ℝ) := by
      rw [hL]
    have h2 : toReal4 (IsLocalization.mk' S4 b t) * (s.1 : ℝ) * (t.1 : ℝ) = (b : ℝ) * (s.1 : ℝ) := by
      calc toReal4 (IsLocalization.mk' S4 b t) * (s.1 : ℝ) * (t.1 : ℝ)
        _ = (toReal4 (IsLocalization.mk' S4 b t) * (t.1 : ℝ)) * (s.1 : ℝ) := by ring
        _ = (b : ℝ) * (s.1 : ℝ) := by rw [hR]
    linarith
  have heqZ : a * t.1 = b * s.1 := by
    exact_mod_cast heqR
  rw [IsLocalization.mk'_eq_iff_eq]
  simpa [mul_comm] using congrArg (algebraMap ℤ S4) heqZ

/-- Canonical ring homomorphism `ℤ[1/4] →+* ZMod 1009` sending `1/4 ↦ 757`. -/
noncomputable def toZMod4 : S4 →+* ZMod 1009 :=
  IsLocalization.Away.lift (4 : ℤ)
    (show IsUnit ((Int.castRingHom (ZMod 1009)) 4) from
      isUnit_iff_exists_inv.mpr ⟨757, by decide⟩)

lemma toZMod4_algebraMap (z : ℤ) : toZMod4 (algebraMap ℤ S4 z) = (z : ZMod 1009) := by
  simp [toZMod4]

lemma toZMod4_invSelf : toZMod4 (IsLocalization.Away.invSelf (4 : ℤ)) = (757 : ZMod 1009) := by
  have h1 : IsLocalization.Away.invSelf (4 : ℤ) * algebraMap ℤ S4 4 = 1 := by
    rw [mul_comm]
    simpa [IsLocalization.Away.invSelf] using
      (IsLocalization.mk'_spec' S4 (1 : ℤ) ⟨(4 : ℤ), Submonoid.mem_powers 4⟩)
  have h2 := congrArg toZMod4 h1
  rw [map_mul, map_one, toZMod4_algebraMap] at h2
  have h4 : (4 : ZMod 1009) * 757 = 1 := by decide
  calc toZMod4 (IsLocalization.Away.invSelf (4 : ℤ))
    _ = toZMod4 (IsLocalization.Away.invSelf (4 : ℤ)) * ((4 : ZMod 1009) * 757) := by rw [h4, mul_one]
    _ = (toZMod4 (IsLocalization.Away.invSelf (4 : ℤ)) * (4 : ZMod 1009)) * 757 := by ring
    _ = 757 := by rw [show (4 : ZMod 1009) = ((4 : ℤ) : ZMod 1009) by decide, h2, one_mul]

/-- Constant embedding `ZMod 1009 →+* DualMod`. -/
def dualC : ZMod 1009 →+* DualMod where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [DualMod.mul_val, DualMod.mul_der]
  map_zero' := rfl
  map_add' a b := by ext <;> simp [DualMod.add_val, DualMod.add_der]

/-- Dual-number evaluation `MvPolynomial (Fin 54) S4 →+* DualMod` along coordinate `j` at `x₀`. -/
noncomputable def dualEval (x₀ : Fin 54 → ℤ) (j : Fin 54) :
    MvPolynomial (Fin 54) S4 →+* DualMod :=
  MvPolynomial.eval₂Hom (dualC.comp toZMod4)
    (fun k => ⟨(x₀ k : ZMod 1009), if k = j then 1 else 0⟩)

lemma dualEval_val (x₀ : Fin 54 → ℤ) (j : Fin 54) (P : MvPolynomial (Fin 54) S4) :
    (dualEval x₀ j P).val = toZMod4 (MvPolynomial.eval (fun k => algebraMap ℤ S4 (x₀ k)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [dualEval, dualC]
  | add p q hp hq =>
    simp [map_add, DualMod.add_val, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, DualMod.mul_val, hp, map_mul, map_mul, MvPolynomial.eval_X, toZMod4_algebraMap]
    simp [dualEval]

lemma dualEval_der (x₀ : Fin 54 → ℤ) (j : Fin 54) (P : MvPolynomial (Fin 54) S4) :
    (dualEval x₀ j P).der =
      toZMod4 (MvPolynomial.eval (fun k => algebraMap ℤ S4 (x₀ k)) (MvPolynomial.pderiv j P)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [dualEval, dualC]
  | add p q hp hq =>
    simp [map_add, DualMod.add_der, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, DualMod.mul_der, dualEval_val, hp, pderiv_mul, pderiv_X, Pi.single_apply,
      map_add, map_add, map_mul, map_mul, map_mul, map_mul, MvPolynomial.eval_X, toZMod4_algebraMap]
    have hXv : (dualEval x₀ j (MvPolynomial.X k)).val = (x₀ k : ZMod 1009) := by simp [dualEval]
    have hXd : (dualEval x₀ j (MvPolynomial.X k)).der = if k = j then 1 else 0 := by simp [dualEval]
    rw [hXv, hXd]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj]

lemma eval_map_toReal4 (x₀ : Fin 54 → ℤ) (P : MvPolynomial (Fin 54) S4) :
    MvPolynomial.eval (fun m => (x₀ m : ℝ)) (MvPolynomial.map toReal4 P) =
      toReal4 (MvPolynomial.eval (fun m => algebraMap ℤ S4 (x₀ m)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a m ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.map_X, MvPolynomial.eval_X,
      MvPolynomial.eval_X, toReal4_algebraMap]

lemma eval_pderiv_map_toReal4 (x₀ : Fin 54 → ℤ) (j : Fin 54) (P : MvPolynomial (Fin 54) S4) :
    MvPolynomial.eval (fun k => (x₀ k : ℝ)) (MvPolynomial.pderiv j (MvPolynomial.map toReal4 P)) =
      toReal4 (MvPolynomial.eval (fun k => algebraMap ℤ S4 (x₀ k)) (MvPolynomial.pderiv j P)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, MvPolynomial.map_X, pderiv_mul, pderiv_mul, pderiv_X, pderiv_X, Pi.single_apply,
      map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_X, toReal4_algebraMap, hp, eval_map_toReal4]
    by_cases hkj : k = j <;> simp [hkj]

/-- `ext44to56` over `MvPolynomial (Fin 54) S4`. -/
noncomputable def ext44to56MvPolyS4 (a : ℤ) : Fin 54 → MvPolynomial (Fin 54) S4 :=
  extractTarget 56
    (ext44to56PolyOf (MvPolynomial.C (IsLocalization.Away.invSelf (4 : ℤ)))
      (MvPolynomial.C (algebraMap ℤ S4 a)) MvPolynomial.X)

lemma map_toReal4_ext44to56MvPolyS4 (a : ℤ) (i : Fin 54) :
    MvPolynomial.map toReal4 (ext44to56MvPolyS4 a i) = ext44to56MvPoly (a : ℝ) i := by
  dsimp only [ext44to56MvPolyS4, ext44to56MvPoly, extractTarget]
  have hmap := map_ext44to56PolyOf (MvPolynomial.map toReal4)
    (MvPolynomial.C (IsLocalization.Away.invSelf (4 : ℤ)))
    (MvPolynomial.C (algebraMap ℤ S4 a)) MvPolynomial.X
  split_ifs <;> rw [← Polynomial.coeff_map, hmap] <;>
    simp [toReal4_invSelf]

/-- Computable `List DualMod` builder for `ext44to56PolyOf ⟨757, 0⟩ ⟨a, 0⟩ p`. -/
def ext44to56DualList (a : ZMod 1009) (p : Fin 54 → DualMod) : List DualMod :=
  let inv4 : DualMod := ⟨757, 0⟩
  let aD : DualMod := ⟨a, 0⟩
  let z := p 0
  let g := p 39
  let u : DualMod := ⟨4, 0⟩ * z + ⟨3, 0⟩ * (z * z + aD)
  let d : DualMod := -(⟨5, 0⟩ * z) - ⟨4, 0⟩ * (z * z + aD)
  let w : DualMod := u + (g - z - ⟨3, 0⟩ * d) * inv4
  let H : List DualMod := [0, 0, 0, w, 0, 1, u, 0, 1]
  let L : List DualMod := [0, -1, d, 0, 1]
  let T : List DualMod := listMul H L
  let D : List DualMod :=
    listAdd (listAdd T [p 41, p 42, p 43, 0, p 44]) (listScale (p 45) H)
  let Q : List DualMod :=
    0 :: (List.ofFn (fun j : Fin 40 => p ⟨j.val + 1, by omega⟩)) ++ [1, z, 0, 1]
  let N0 : List DualMod := listMul Q D
  let TH : List DualMod := listMul T H
  let T2 : List DualMod := listMul T T
  let B4 : List (List DualMod) :=
    [[1], [0, 1], [0, 0, 1], [0, 0, 0, 0, 1], H, T, TH, T2]
  let N1 := listAdd N0 (listScale (p 46) (B4.getD 0 []))
  let N2 := listAdd N1 (listScale (p 47) (B4.getD 1 []))
  let N3 := listAdd N2 (listScale (p 48) (B4.getD 2 []))
  let N4 := listAdd N3 (listScale (p 49) (B4.getD 3 []))
  let N5 := listAdd N4 (listScale (p 50) (B4.getD 4 []))
  let N6 := listAdd N5 (listScale (p 51) (B4.getD 5 []))
  let N7 := listAdd N6 (listScale (p 52) (B4.getD 6 []))
  listAdd N7 (listScale (p 53) (B4.getD 7 []))

private lemma toPoly_Q_dual (p : Fin 54 → DualMod) :
    toPoly (0 :: (List.ofFn (fun j : Fin 40 => p ⟨j.val + 1, by omega⟩)) ++ [1, p 0, 0, 1]) =
      QPolyFull 44 (p 0) 0 (fun j : Fin 40 => p ⟨j.val + 1, by omega⟩) := by
  have hL : ∀ n (f : Fin n → DualMod),
      toPoly (0 :: List.ofFn f) = ∑ j : Fin n, Polynomial.C (f j) * Polynomial.X ^ (j.val + 1) := by
    intro n f
    induction n with
    | zero => simp [toPoly]
    | succ m ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ]
      simp only [toPoly, map_zero, zero_add, Fin.val_zero, zero_add, pow_one, Fin.val_succ]
      have hshift : toPoly (0 :: List.ofFn (fun i : Fin m => f i.succ)) =
          Polynomial.X * toPoly (List.ofFn (fun i : Fin m => f i.succ)) := by
        simp [toPoly]
      have hih := ih (fun i : Fin m => f i.succ)
      rw [hshift] at hih
      rw [mul_add, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C (f 0)), mul_assoc, hih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have hApp : ∀ (l1 l2 : List DualMod),
      toPoly (l1 ++ l2) = toPoly l1 + Polynomial.X ^ l1.length * toPoly l2 := by
    intro l1 l2
    induction l1 with
    | nil => simp [toPoly]
    | cons a t ih =>
      simp only [List.cons_append, List.length_cons, toPoly, ih, pow_succ]
      ring
  rw [hApp, hL]
  have hlen : (0 :: List.ofFn (fun j : Fin 40 => p ⟨j.val + 1, by omega⟩)).length = 41 := by simp
  rw [hlen]
  simp only [QPolyFull, toPoly, map_zero, map_one, zero_add, mul_zero, add_zero]
  ring

lemma toPoly_ext44to56DualList (a : ZMod 1009) (p : Fin 54 → DualMod) :
    toPoly (ext44to56DualList a p) = ext44to56PolyOf ⟨757, 0⟩ ⟨a, 0⟩ p := by
  dsimp only [ext44to56DualList, ext44to56PolyOf]
  have h3 : ((3 : ℕ) : DualMod) = ⟨3, 0⟩ := rfl
  have h4 : ((4 : ℕ) : DualMod) = ⟨4, 0⟩ := rfl
  have h5 : ((5 : ℕ) : DualMod) = ⟨5, 0⟩ := rfl
  have hH : toPoly ([0, 0, 0,
      (⟨4, 0⟩ * p 0 + ⟨3, 0⟩ * (p 0 * p 0 + ⟨a, 0⟩)) +
        (p 39 - p 0 - ⟨3, 0⟩ * (-(⟨5, 0⟩ * p 0) - ⟨4, 0⟩ * (p 0 * p 0 + ⟨a, 0⟩))) * ⟨757, 0⟩,
      0, 1, ⟨4, 0⟩ * p 0 + ⟨3, 0⟩ * (p 0 * p 0 + ⟨a, 0⟩), 0, 1] : List DualMod) =
      HPoly 4 ⟨757, 0⟩ ⟨a, 0⟩ (p 0) (p 39) := by
    simp only [toPoly, HPoly, uVal, dVal, wVal, map_zero, map_one, map_add, map_sub, map_neg,
      map_mul, map_pow, zero_add, mul_zero, add_zero, Nat.reduceSub, Nat.reduceAdd, h3, h4, h5]
    ring
  have hL : toPoly ([0, -1, -(⟨5, 0⟩ * p 0) - ⟨4, 0⟩ * (p 0 * p 0 + ⟨a, 0⟩), 0, 1] : List DualMod) =
      LPoly 4 ⟨a, 0⟩ (p 0) := by
    simp only [toPoly, LPoly, dVal, map_zero, map_one, map_add, map_sub, map_neg,
      map_mul, map_pow, zero_add, mul_zero, add_zero, Nat.reduceAdd, h4, h5]
    ring
  simp only [toPoly_listAdd, toPoly_listMul, toPoly_listScale, toPoly_Q_dual, hH, hL,
    List.getD_cons_zero, List.getD_cons_succ]
  simp only [DPoly, linCombB4, Fin.sum_univ_eight, basisB4, TPoly, toPoly,
    map_zero, map_one, zero_add, mul_zero, add_zero, mul_one]
  have hd0 : (⟨(0 : Fin 5).val + 41, by omega⟩ : Fin 54) = 41 := rfl
  have hd1 : (⟨(1 : Fin 5).val + 41, by omega⟩ : Fin 54) = 42 := rfl
  have hd2 : (⟨(2 : Fin 5).val + 41, by omega⟩ : Fin 54) = 43 := rfl
  have hd3 : (⟨(3 : Fin 5).val + 41, by omega⟩ : Fin 54) = 44 := rfl
  have hd4 : (⟨(4 : Fin 5).val + 41, by omega⟩ : Fin 54) = 45 := rfl
  have hw0 : (⟨(0 : Fin 8).val + 46, by omega⟩ : Fin 54) = 46 := rfl
  have hw1 : (⟨(1 : Fin 8).val + 46, by omega⟩ : Fin 54) = 47 := rfl
  have hw2 : (⟨(2 : Fin 8).val + 46, by omega⟩ : Fin 54) = 48 := rfl
  have hw3 : (⟨(3 : Fin 8).val + 46, by omega⟩ : Fin 54) = 49 := rfl
  have hw4 : (⟨(4 : Fin 8).val + 46, by omega⟩ : Fin 54) = 50 := rfl
  have hw5 : (⟨(5 : Fin 8).val + 46, by omega⟩ : Fin 54) = 51 := rfl
  have hw6 : (⟨(6 : Fin 8).val + 46, by omega⟩ : Fin 54) = 52 := rfl
  have hw7 : (⟨(7 : Fin 8).val + 46, by omega⟩ : Fin 54) = 53 := rfl
  simp only [hd0, hd1, hd2, hd3, hd4, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  ring

/-- Extract the 54 derivative entries of column `j` at witness `x₀` in `ZMod 1009`. -/
def ext44to56DualCol (a : ZMod 1009) (x₀ : Fin 54 → ZMod 1009) (j : Fin 54) : Fin 54 → ZMod 1009 :=
  let p : Fin 54 → DualMod := fun k => ⟨x₀ k, if k = j then 1 else 0⟩
  let N := ext44to56DualList a p
  fun i => (if i.val = 0 then listCoeff N 54 else listCoeff N (i.val - 1)).der

/-- Bridge theorem: if `ext44to56DualCol` matches a literal invertible 54×54 `ZMod 1009` matrix,
then `eval x₀_ℝ (jacobianMatrix (ext44to56MvPoly (a : ℝ))).det ≠ 0`. -/
theorem jacobian_det_ne_zero_of_mod1009_inv (a : ℤ) (x₀ : Fin 54 → ℤ)
    (Jlit invJ : Matrix (Fin 54) (Fin 54) (ZMod 1009))
    (hmatch : ∀ i j : Fin 54, ext44to56DualCol (a : ZMod 1009) (fun k => (x₀ k : ZMod 1009)) j i = Jlit i j)
    (hinv : Jlit * invJ = 1) :
    MvPolynomial.eval (fun k => (x₀ k : ℝ)) (jacobianMatrix (ext44to56MvPoly (a : ℝ))).det ≠ 0 := by
  let J_S4 : Matrix (Fin 54) (Fin 54) S4 :=
    Matrix.of fun i j =>
      MvPolynomial.eval (fun k => algebraMap ℤ S4 (x₀ k)) (MvPolynomial.pderiv j (ext44to56MvPolyS4 a i))
  have hreal : (jacobianMatrix (ext44to56MvPoly (a : ℝ))).map (MvPolynomial.eval (fun k => (x₀ k : ℝ))) =
      J_S4.map toReal4 := by
    ext i j
    simp only [Matrix.map_apply, jacobianMatrix, Matrix.of_apply, J_S4,
      ← map_toReal4_ext44to56MvPolyS4 a i, eval_pderiv_map_toReal4]
  have hmod : J_S4.map toZMod4 = Jlit := by
    ext i j
    simp only [Matrix.map_apply, J_S4, Matrix.of_apply, ← dualEval_der x₀ j]
    have hpoly : dualEval x₀ j (ext44to56MvPolyS4 a i) =
        extractTarget 56 (toPoly (ext44to56DualList (a : ZMod 1009)
          (fun k => ⟨(x₀ k : ZMod 1009), if k = j then 1 else 0⟩))) i := by
      dsimp only [ext44to56MvPolyS4, extractTarget]
      have hmap : (ext44to56PolyOf (MvPolynomial.C (IsLocalization.Away.invSelf (4 : ℤ)))
            (MvPolynomial.C (algebraMap ℤ S4 a)) MvPolynomial.X).map (dualEval x₀ j) =
          toPoly (ext44to56DualList (a : ZMod 1009)
            (fun k => ⟨(x₀ k : ZMod 1009), if k = j then 1 else 0⟩)) := by
        have hmap0 := map_ext44to56PolyOf (dualEval x₀ j)
          (MvPolynomial.C (IsLocalization.Away.invSelf (4 : ℤ)))
          (MvPolynomial.C (algebraMap ℤ S4 a)) MvPolynomial.X
        rw [hmap0, toPoly_ext44to56DualList]
        have h1 : dualEval x₀ j (MvPolynomial.C (IsLocalization.Away.invSelf (4 : ℤ))) = ⟨757, 0⟩ := by
          simp [dualEval, dualC, toZMod4_invSelf]
        have h2 : dualEval x₀ j (MvPolynomial.C (algebraMap ℤ S4 a)) = ⟨(a : ZMod 1009), 0⟩ := by
          simp [dualEval, dualC]; rfl
        have h3 : (fun k : Fin 54 => dualEval x₀ j (MvPolynomial.X k)) =
            (fun k => ⟨(x₀ k : ZMod 1009), if k = j then 1 else 0⟩) := by
          funext k; simp [dualEval]
        rw [h1, h2, h3]
      split_ifs <;> rw [← Polynomial.coeff_map, hmap]
    rw [hpoly, ← hmatch i j]
    dsimp only [extractTarget, ext44to56DualCol]
    split_ifs <;> simp [toPoly_listCoeff]
  have hdet_mod_ne : toZMod4 J_S4.det ≠ 0 := by
    have h1 : toZMod4 J_S4.det = Jlit.det := by
      rw [← hmod]
      exact RingHom.map_det toZMod4 J_S4
    rw [h1]
    intro h0
    have hmul := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hmul
    exact absurd hmul (by decide)
  have hdet_S4_ne : J_S4.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdet_mod_ne
    exact hdet_mod_ne rfl
  have hdet_real_eq : MvPolynomial.eval (fun k => (x₀ k : ℝ))
      (jacobianMatrix (ext44to56MvPoly (a : ℝ))).det = toReal4 J_S4.det := by
    rw [RingHom.map_det (MvPolynomial.eval (fun k => (x₀ k : ℝ))),
      RingHom.map_det toReal4 J_S4]
    exact congrArg Matrix.det hreal
  rw [hdet_real_eq]
  intro h0
  exact hdet_S4_ne (toReal4_injective (by rw [h0, map_zero]))


/-- Fast single-pass column verifier (avoids recomputing `ext44to56DualList` 54 times per column). -/
def checkColAux (N : List DualMod) (J : Array (Array ℕ)) (j : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let lhs := (if i = 0 then listCoeff N 54 else listCoeff N (i - 1)).der
    let rhs : ZMod 1009 := ((J.getD i #[]).getD j 0 : ℕ)
    (lhs == rhs) && checkColAux N J j i

lemma checkColAux_sound (N : List DualMod) (J : Array (Array ℕ)) (j : ℕ) :
    ∀ n, checkColAux N J j n = true →
      ∀ i < n, (if i = 0 then listCoeff N 54 else listCoeff N (i - 1)).der =
        (((J.getD i #[]).getD j 0 : ℕ) : ZMod 1009) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro hn i hi
    simp only [checkColAux, Bool.and_eq_true, beq_iff_eq] at hn
    by_cases him : i = m
    · subst him; exact hn.1
    · exact ih hn.2 i (by omega)

def checkColRange (a : ZMod 1009) (x₀ : Fin 54 → ZMod 1009) (J : Array (Array ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | cnt + 1 =>
    let j := lo + cnt
    (if h : j < 54 then
      let p : Fin 54 → DualMod := fun k => ⟨x₀ k, if k = ⟨j, h⟩ then 1 else 0⟩
      let N := ext44to56DualList a p
      checkColAux N J j 54
     else true) && checkColRange a x₀ J lo cnt

lemma checkColRange_sound (a : ZMod 1009) (x₀ : Fin 54 → ZMod 1009) (J : Array (Array ℕ)) (lo : ℕ) :
    ∀ cnt, checkColRange a x₀ J lo cnt = true →
      ∀ j : Fin 54, lo ≤ j.val → j.val < lo + cnt →
        ∀ i : Fin 54, ext44to56DualCol a x₀ j i = (((J.getD i.val #[]).getD j.val 0 : ℕ) : ZMod 1009) := by
  intro cnt
  induction cnt with
  | zero => intro _ j hlo hhi; omega
  | succ m ih =>
    intro h j hlo hhi i
    simp only [checkColRange, Bool.and_eq_true] at h
    by_cases hjm : j.val = lo + m
    · have hlt : lo + m < 54 := by omega
      have h1 := h.1
      simp only [hlt, ↓reduceDIte] at h1
      have hcol := checkColAux_sound _ J (lo + m) 54 h1 i.val i.isLt
      have hj_eq : j = ⟨lo + m, hlt⟩ := Fin.ext hjm
      subst hj_eq
      exact hcol
    · exact ih h.2 j hlo (by omega) i

/-- Fast `Nat` mod-1009 matrix-product verifier bridged to `Matrix (Fin 54) (Fin 54) (ZMod 1009)`. -/
def matOfNatArr {n : ℕ} (arr : Array (Array ℕ)) : Matrix (Fin n) (Fin n) (ZMod 1009) :=
  Matrix.of fun i j => (((arr.getD i.val #[]).getD j.val 0 : ℕ) : ZMod 1009)

def dotModNat (row : Array ℕ) (B : Array (Array ℕ)) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc % 1009
  | r + 1, acc => dotModNat row B j r ((acc + row.getD r 0 * (B.getD r #[]).getD j 0) % 1009)

lemma dotModNat_cast (row : Array ℕ) (B : Array (Array ℕ)) (j : ℕ) :
    ∀ n acc, ((dotModNat row B j n acc : ℕ) : ZMod 1009) =
      (acc : ZMod 1009) + ∑ r : Fin n, ((row.getD r.val 0 : ℕ) : ZMod 1009) * (((B.getD r.val #[]).getD j 0 : ℕ) : ZMod 1009) := by
  intro n
  induction n with
  | zero =>
    intro acc
    simp [dotModNat, ZMod.natCast_mod]
  | succ m ih =>
    intro acc
    rw [dotModNat, ih, Fin.sum_univ_castSucc]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Fin.val_castSucc, Fin.val_last]
    ring

def checkRowNat (A B : Array (Array ℕ)) (i : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (dotModNat (A.getD i #[]) B j 54 0 == (if i == j then 1 else 0)) && checkRowNat A B i j

lemma checkRowNat_sound (A B : Array (Array ℕ)) (i : ℕ) :
    ∀ n, checkRowNat A B i n = true →
      ∀ j < n, dotModNat (A.getD i #[]) B j 54 0 = if i = j then 1 else 0 := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    simp only [checkRowNat, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hjm : j = m
    · subst hjm; simpa using h.1
    · exact ih h.2 j (by omega)

def checkInvNat (A B : Array (Array ℕ)) : ℕ → Bool
  | 0 => true
  | i + 1 => checkRowNat A B i 54 && checkInvNat A B i

lemma checkInvNat_sound (A B : Array (Array ℕ)) (h : checkInvNat A B 54 = true) :
    matOfNatArr (n := 54) A * matOfNatArr (n := 54) B = 1 := by
  have hrow : ∀ n, checkInvNat A B n = true → ∀ i < n, checkRowNat A B i 54 = true := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro hn i hi
      simp only [checkInvNat, Bool.and_eq_true] at hn
      by_cases him : i = m
      · subst him; exact hn.1
      · exact ih hn.2 i (by omega)
  ext i j
  have hdot := checkRowNat_sound A B i.val 54 (hrow 54 h i.val i.isLt) j.val j.isLt
  have hcast := dotModNat_cast (A.getD i.val #[]) B j.val 54 0
  rw [hdot, Nat.cast_zero, zero_add] at hcast
  change (∑ r : Fin 54, (((A.getD i.val #[]).getD r.val 0 : ℕ) : ZMod 1009) *
      (((B.getD r.val #[]).getD j.val 0 : ℕ) : ZMod 1009)) = if i = j then 1 else 0
  rw [← hcast]
  by_cases hij : i = j
  · subst hij; simp
  · have hv : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    simp [hij, hv]

private def witnessX0_a1_arr : Array ℤ := #[1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -34, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def witnessX0_a1 : Fin 54 → ℤ := fun k => witnessX0_a1_arr.getD k.val 0
private def jacLit54_a1_arr : Array (Array ℕ) := #[
  #[1007, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0],
  #[524, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 1, 0, 11, 0, 0, 0, 1, 0, 998, 0, 0],
  #[0, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 11, 0, 0, 0, 0, 1, 866, 0, 0],
  #[593, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 501, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 10, 1008, 0, 0],
  #[118, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 997, 888, 0],
  #[511, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 1, 0, 0, 0, 10, 0, 0, 0, 0, 1, 879, 445, 121],
  #[241, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 987, 119],
  #[749, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1006, 624, 291],
  #[521, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 1, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 166, 550],
  #[482, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 976, 239],
  #[108, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 583, 880],
  #[534, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 717, 470],
  #[986, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1005, 951],
  #[857, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 849, 740],
  #[10, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 1, 795],
  #[498, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 778],
  #[749, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 985],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 758],
  #[1006, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1003],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 11, 2, 1, 1, 0, 975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 999, 507, 2, 1, 1, 0, 0, 635, 0, 0, 0, 0, 0, 0, 0, 0],
  #[664, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 503, 11, 0, 1, 1, 975, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 221, 999, 1, 0, 1, 0, 986, 0, 0, 0, 0, 0, 0, 0, 0],
  #[680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 997, 9, 867, 0, 1, 0, 1, 680, 0, 0, 0, 0, 0, 0, 0, 0],
  #[702, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 985, 9, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[259, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 877, 997, 0, 0, 0, 0, 997, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1005, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 880, 0, 0, 0, 1, 10, 0, 0, 0, 0, 0, 0, 0, 0],
  #[439, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1003, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[630, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1006, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0],
  #[498, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 758, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[743, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def invJac54_a1_arr : Array (Array ℕ) := #[
  #[504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[256, 0, 0, 0, 222, 0, 352, 442, 193, 858, 129, 261, 978, 950, 138, 564, 329, 773, 689, 61, 842, 575, 918, 84, 679, 77, 354, 939, 824, 106, 814, 239, 206, 223, 72, 461, 534, 540, 242, 948, 117, 815, 661, 745, 741, 736, 707, 196, 788, 20, 986, 758, 853, 211],
  #[813, 0, 0, 0, 962, 0, 686, 544, 498, 445, 715, 143, 734, 448, 904, 196, 172, 162, 22, 304, 742, 142, 772, 647, 991, 292, 525, 13, 724, 570, 273, 142, 305, 583, 615, 146, 16, 678, 399, 293, 183, 331, 754, 542, 453, 720, 62, 256, 549, 117, 176, 170, 987, 487],
  #[444, 0, 0, 0, 247, 0, 260, 649, 231, 623, 772, 360, 865, 582, 44, 245, 250, 980, 746, 351, 888, 563, 177, 448, 788, 615, 73, 73, 223, 628, 100, 653, 719, 392, 518, 107, 603, 203, 731, 987, 52, 36, 399, 319, 306, 571, 7, 939, 960, 654, 465, 767, 467, 182],
  #[165, 0, 0, 0, 673, 0, 343, 437, 0, 1001, 368, 837, 137, 507, 935, 898, 737, 160, 296, 29, 311, 402, 756, 457, 256, 195, 419, 306, 537, 290, 694, 413, 417, 17, 8, 469, 585, 320, 304, 665, 30, 623, 522, 673, 866, 705, 942, 615, 92, 638, 447, 373, 612, 942],
  #[285, 0, 0, 0, 783, 0, 659, 579, 347, 73, 7, 575, 525, 214, 699, 196, 296, 184, 394, 459, 739, 214, 685, 836, 36, 295, 665, 404, 598, 880, 791, 825, 137, 40, 323, 622, 962, 4, 520, 116, 14, 825, 422, 432, 289, 33, 91, 870, 589, 54, 532, 773, 827, 341],
  #[177, 0, 0, 0, 599, 0, 38, 877, 600, 747, 728, 745, 536, 857, 820, 923, 178, 586, 604, 799, 239, 295, 476, 278, 254, 642, 960, 199, 614, 763, 698, 101, 750, 766, 340, 810, 381, 482, 474, 833, 107, 23, 996, 488, 931, 871, 206, 637, 990, 609, 127, 964, 341, 318],
  #[566, 0, 0, 0, 713, 0, 487, 383, 122, 957, 447, 536, 861, 751, 319, 494, 462, 770, 742, 762, 735, 297, 910, 832, 451, 372, 138, 79, 940, 733, 770, 329, 103, 517, 901, 785, 419, 446, 536, 697, 475, 741, 991, 184, 146, 40, 755, 661, 739, 456, 375, 427, 621, 443],
  #[598, 0, 0, 0, 593, 0, 58, 194, 419, 560, 600, 706, 780, 651, 659, 8, 880, 215, 780, 205, 540, 641, 762, 455, 961, 901, 925, 417, 932, 116, 733, 61, 734, 722, 890, 657, 12, 965, 271, 359, 951, 170, 14, 300, 36, 410, 573, 90, 686, 796, 856, 285, 161, 510],
  #[291, 0, 0, 0, 1002, 0, 179, 515, 947, 802, 377, 183, 793, 16, 922, 210, 233, 960, 877, 799, 308, 754, 777, 83, 870, 235, 236, 189, 526, 276, 667, 901, 577, 919, 384, 314, 110, 284, 144, 973, 922, 856, 835, 244, 39, 422, 183, 597, 309, 612, 337, 794, 13, 309],
  #[385, 0, 0, 0, 377, 0, 607, 686, 456, 494, 731, 119, 594, 132, 851, 884, 357, 350, 559, 704, 3, 351, 846, 337, 37, 155, 799, 866, 516, 36, 935, 880, 405, 359, 431, 188, 153, 80, 264, 284, 283, 310, 398, 372, 506, 701, 350, 888, 190, 58, 958, 1004, 503, 997],
  #[192, 0, 0, 0, 755, 0, 229, 62, 304, 936, 401, 627, 521, 596, 742, 511, 562, 371, 96, 897, 784, 311, 730, 188, 858, 368, 379, 421, 192, 865, 518, 1002, 429, 327, 463, 825, 607, 231, 612, 89, 383, 25, 492, 160, 901, 823, 55, 772, 172, 106, 970, 841, 252, 461],
  #[831, 0, 0, 0, 951, 0, 904, 895, 783, 874, 521, 558, 293, 589, 930, 765, 488, 871, 577, 899, 955, 47, 425, 282, 265, 687, 262, 790, 10, 471, 367, 923, 836, 806, 988, 42, 840, 588, 281, 759, 369, 309, 508, 579, 242, 202, 561, 263, 867, 492, 942, 489, 825, 685],
  #[650, 0, 0, 0, 1, 0, 858, 339, 704, 786, 407, 277, 861, 404, 881, 531, 563, 878, 303, 263, 427, 873, 101, 963, 678, 89, 436, 373, 733, 485, 540, 976, 125, 278, 87, 2, 868, 889, 61, 781, 855, 980, 539, 147, 786, 503, 296, 743, 329, 314, 615, 598, 791, 489],
  #[140, 0, 0, 0, 816, 0, 172, 426, 948, 718, 727, 201, 528, 180, 645, 432, 985, 871, 16, 479, 651, 618, 822, 294, 887, 834, 330, 395, 888, 615, 849, 255, 887, 455, 483, 31, 993, 503, 324, 763, 858, 976, 440, 579, 194, 673, 418, 323, 427, 56, 415, 134, 634, 591],
  #[592, 0, 0, 0, 903, 0, 646, 323, 557, 317, 443, 1005, 296, 332, 392, 574, 450, 850, 71, 909, 30, 93, 289, 557, 301, 454, 198, 935, 167, 996, 740, 425, 14, 856, 171, 664, 246, 487, 487, 794, 630, 464, 364, 550, 264, 722, 167, 9, 746, 995, 237, 969, 146, 759],
  #[598, 0, 0, 0, 115, 0, 100, 475, 337, 948, 199, 687, 612, 842, 143, 179, 332, 19, 916, 218, 432, 735, 1006, 770, 941, 607, 884, 85, 302, 984, 85, 893, 197, 208, 951, 837, 139, 237, 954, 488, 127, 868, 521, 202, 404, 17, 507, 204, 752, 177, 103, 337, 491, 95],
  #[927, 0, 0, 0, 200, 0, 513, 477, 581, 589, 426, 896, 193, 644, 684, 992, 807, 595, 556, 169, 300, 81, 532, 750, 728, 717, 15, 499, 335, 47, 580, 183, 875, 275, 171, 741, 416, 868, 385, 616, 472, 414, 734, 256, 143, 150, 299, 685, 867, 428, 176, 836, 973, 775],
  #[277, 0, 0, 0, 711, 0, 102, 13, 545, 19, 58, 495, 531, 878, 797, 432, 660, 725, 404, 450, 370, 45, 10, 730, 978, 646, 328, 581, 530, 249, 236, 22, 669, 424, 704, 461, 487, 126, 301, 106, 184, 570, 843, 614, 667, 213, 308, 554, 662, 992, 719, 896, 412, 999],
  #[303, 0, 0, 0, 439, 0, 701, 214, 819, 402, 652, 545, 566, 722, 717, 300, 701, 771, 544, 870, 189, 591, 177, 865, 675, 157, 6, 666, 50, 44, 32, 370, 592, 954, 640, 871, 298, 213, 927, 936, 446, 52, 673, 702, 523, 713, 748, 774, 631, 805, 494, 642, 548, 960],
  #[359, 0, 0, 0, 764, 0, 516, 700, 837, 224, 846, 617, 484, 477, 919, 720, 819, 640, 197, 675, 133, 656, 721, 226, 990, 434, 465, 377, 660, 725, 419, 624, 179, 172, 877, 294, 309, 753, 419, 66, 403, 328, 777, 386, 630, 732, 986, 558, 695, 211, 384, 67, 890, 760],
  #[643, 0, 0, 0, 825, 0, 632, 521, 69, 218, 13, 1008, 133, 1000, 994, 224, 449, 691, 460, 145, 325, 242, 190, 25, 907, 864, 305, 999, 126, 164, 74, 6, 869, 700, 58, 946, 770, 117, 531, 857, 386, 610, 842, 510, 427, 322, 812, 836, 968, 178, 41, 730, 390, 348],
  #[217, 0, 0, 0, 732, 0, 818, 18, 569, 31, 325, 241, 294, 430, 916, 294, 744, 194, 663, 808, 989, 574, 1007, 418, 71, 388, 459, 3, 970, 913, 685, 337, 200, 515, 571, 912, 879, 966, 846, 921, 212, 596, 427, 940, 664, 471, 20, 395, 761, 980, 354, 257, 500, 959],
  #[863, 0, 0, 0, 9, 0, 143, 913, 828, 718, 71, 979, 960, 441, 983, 932, 681, 976, 352, 705, 666, 188, 677, 744, 13, 412, 712, 65, 627, 556, 681, 855, 424, 318, 630, 960, 98, 200, 846, 927, 963, 201, 47, 940, 409, 816, 928, 420, 568, 290, 290, 413, 374, 437],
  #[11, 0, 0, 0, 602, 0, 372, 109, 981, 997, 35, 948, 676, 776, 429, 524, 177, 888, 45, 915, 719, 480, 96, 305, 417, 641, 50, 71, 798, 93, 943, 325, 873, 385, 425, 564, 409, 496, 719, 966, 892, 563, 230, 877, 424, 305, 284, 67, 657, 523, 237, 682, 701, 962],
  #[33, 0, 0, 0, 904, 0, 938, 421, 77, 43, 729, 613, 629, 639, 656, 449, 631, 465, 263, 968, 867, 650, 254, 277, 10, 173, 930, 910, 990, 573, 290, 848, 383, 483, 52, 776, 127, 859, 543, 202, 18, 409, 132, 663, 989, 154, 901, 163, 315, 672, 525, 472, 293, 308],
  #[640, 0, 0, 0, 13, 0, 733, 875, 320, 464, 988, 197, 808, 933, 769, 277, 591, 659, 194, 996, 0, 610, 26, 273, 528, 71, 857, 577, 437, 527, 857, 432, 231, 97, 205, 961, 556, 158, 215, 308, 909, 224, 599, 887, 282, 905, 477, 38, 726, 896, 399, 424, 170, 565],
  #[721, 0, 0, 0, 294, 0, 911, 835, 345, 622, 774, 572, 692, 889, 294, 36, 0, 672, 972, 387, 946, 877, 663, 795, 888, 500, 848, 196, 585, 268, 860, 44, 500, 119, 745, 186, 316, 914, 749, 422, 876, 583, 798, 867, 354, 571, 500, 831, 367, 1007, 324, 364, 603, 866],
  #[60, 0, 0, 0, 20, 0, 630, 521, 480, 1003, 58, 46, 474, 883, 1007, 78, 594, 568, 813, 315, 186, 84, 242, 252, 632, 437, 103, 292, 417, 884, 433, 431, 428, 776, 34, 393, 180, 670, 389, 50, 146, 95, 11, 799, 357, 659, 104, 303, 14, 22, 793, 828, 157, 328],
  #[486, 0, 0, 0, 146, 0, 58, 651, 239, 907, 200, 910, 150, 274, 579, 763, 600, 150, 721, 712, 361, 291, 422, 229, 621, 892, 235, 712, 655, 570, 165, 995, 316, 256, 910, 922, 454, 560, 134, 132, 62, 628, 137, 651, 602, 263, 308, 140, 693, 275, 947, 279, 495, 325],
  #[230, 0, 0, 0, 860, 0, 435, 399, 858, 241, 178, 339, 792, 311, 85, 345, 312, 46, 754, 644, 964, 759, 960, 820, 583, 290, 460, 437, 599, 43, 187, 497, 275, 129, 880, 419, 469, 181, 238, 907, 260, 596, 232, 495, 3, 17, 255, 530, 413, 887, 827, 746, 910, 26],
  #[153, 0, 0, 0, 654, 0, 299, 662, 131, 13, 902, 182, 323, 813, 100, 390, 385, 356, 925, 477, 425, 378, 629, 786, 978, 298, 199, 470, 7, 541, 788, 336, 73, 805, 869, 32, 310, 650, 471, 652, 917, 947, 999, 451, 373, 131, 753, 238, 756, 451, 874, 198, 466, 503],
  #[542, 0, 0, 0, 655, 0, 766, 635, 220, 814, 540, 22, 660, 755, 382, 478, 614, 250, 510, 422, 760, 926, 928, 355, 295, 204, 408, 779, 259, 648, 363, 469, 71, 57, 617, 345, 220, 513, 433, 840, 8, 318, 608, 927, 226, 290, 646, 935, 511, 306, 287, 443, 960, 752],
  #[243, 0, 0, 0, 260, 0, 460, 468, 56, 72, 129, 947, 850, 419, 286, 462, 51, 483, 863, 108, 721, 623, 304, 648, 291, 260, 357, 346, 672, 504, 163, 672, 813, 790, 135, 374, 449, 100, 407, 972, 283, 657, 990, 563, 650, 84, 137, 154, 700, 231, 759, 982, 34, 689],
  #[377, 0, 0, 0, 433, 0, 468, 91, 308, 922, 670, 625, 313, 736, 398, 560, 118, 340, 584, 496, 256, 433, 246, 43, 238, 146, 733, 228, 384, 13, 666, 241, 519, 165, 426, 857, 870, 14, 46, 746, 789, 494, 744, 478, 277, 153, 76, 203, 939, 663, 774, 578, 766, 865],
  #[930, 0, 0, 0, 635, 0, 554, 266, 329, 900, 143, 190, 163, 215, 205, 880, 733, 736, 375, 107, 773, 78, 340, 681, 238, 155, 436, 581, 64, 184, 2, 142, 444, 63, 108, 523, 705, 296, 561, 338, 532, 86, 506, 18, 769, 357, 135, 922, 6, 114, 332, 495, 443, 429],
  #[885, 0, 0, 0, 276, 0, 348, 201, 611, 660, 531, 410, 2, 40, 487, 886, 634, 990, 624, 97, 981, 419, 966, 451, 831, 152, 637, 618, 676, 752, 669, 460, 496, 873, 502, 403, 975, 841, 629, 508, 866, 611, 372, 809, 534, 358, 422, 493, 823, 883, 938, 22, 425, 893],
  #[476, 0, 0, 0, 548, 0, 521, 425, 446, 300, 384, 736, 727, 408, 741, 966, 917, 918, 125, 372, 594, 26, 786, 227, 752, 388, 818, 530, 694, 734, 337, 720, 148, 21, 36, 847, 235, 435, 187, 449, 850, 365, 505, 6, 929, 119, 45, 980, 338, 38, 447, 165, 247, 139],
  #[509, 0, 0, 0, 809, 0, 620, 957, 95, 82, 670, 107, 44, 838, 142, 708, 365, 372, 875, 586, 122, 182, 457, 580, 219, 698, 681, 683, 822, 93, 341, 1004, 27, 147, 252, 884, 636, 18, 300, 116, 905, 537, 508, 42, 449, 833, 315, 806, 348, 266, 95, 147, 81, 976],
  #[401, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 808, 0],
  #[558, 0, 0, 0, 274, 0, 765, 717, 223, 150, 192, 368, 868, 204, 875, 483, 963, 459, 567, 186, 297, 13, 393, 618, 376, 194, 409, 265, 347, 367, 673, 360, 74, 515, 18, 928, 622, 722, 598, 729, 425, 687, 757, 3, 969, 564, 527, 490, 169, 19, 223, 587, 222, 575],
  #[138, 0, 0, 0, 933, 0, 47, 873, 914, 131, 329, 563, 876, 957, 554, 418, 367, 857, 837, 289, 986, 395, 125, 870, 178, 198, 350, 814, 372, 602, 929, 524, 413, 732, 373, 22, 327, 388, 181, 699, 878, 67, 3, 50, 697, 541, 321, 850, 77, 103, 211, 836, 126, 765],
  #[595, 0, 0, 0, 660, 0, 515, 748, 350, 889, 868, 188, 544, 999, 107, 808, 114, 76, 475, 1008, 634, 784, 260, 357, 864, 510, 85, 232, 142, 897, 195, 914, 262, 881, 726, 936, 375, 118, 265, 454, 595, 707, 410, 474, 880, 760, 987, 246, 862, 77, 112, 274, 73, 517],
  #[105, 0, 0, 0, 778, 0, 895, 761, 496, 90, 137, 761, 741, 358, 798, 2, 684, 172, 561, 981, 606, 66, 402, 139, 633, 361, 255, 915, 397, 115, 531, 517, 43, 630, 418, 948, 813, 384, 796, 558, 753, 911, 896, 546, 746, 122, 157, 17, 169, 294, 329, 355, 925, 807],
  #[830, 0, 0, 0, 886, 0, 893, 424, 401, 256, 924, 613, 711, 560, 484, 772, 121, 360, 94, 272, 308, 925, 546, 417, 631, 656, 744, 933, 582, 90, 64, 124, 790, 523, 738, 71, 617, 689, 655, 271, 384, 638, 430, 743, 298, 826, 119, 414, 505, 539, 74, 283, 406, 221],
  #[318, 0, 0, 0, 735, 0, 244, 292, 786, 859, 817, 641, 141, 805, 134, 526, 46, 550, 442, 823, 712, 996, 616, 391, 633, 815, 600, 744, 662, 642, 336, 649, 935, 494, 991, 81, 387, 287, 411, 280, 584, 322, 252, 1006, 40, 445, 482, 519, 840, 990, 786, 422, 787, 435],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[615, 0, 1, 0, 863, 0, 610, 703, 911, 20, 551, 185, 164, 111, 317, 27, 313, 388, 492, 659, 190, 39, 975, 55, 152, 734, 305, 265, 822, 301, 275, 246, 390, 54, 564, 526, 148, 81, 586, 371, 14, 127, 345, 214, 580, 741, 990, 972, 144, 886, 821, 424, 30, 33],
  #[216, 0, 0, 1, 250, 0, 418, 420, 63, 704, 986, 863, 904, 682, 315, 32, 27, 150, 1004, 356, 832, 122, 952, 60, 315, 941, 704, 20, 965, 852, 816, 199, 832, 608, 232, 453, 766, 294, 931, 633, 245, 98, 190, 207, 256, 270, 950, 470, 751, 692, 533, 989, 988, 38],
  #[290, 0, 0, 0, 846, 1, 279, 22, 83, 285, 702, 228, 196, 967, 157, 856, 277, 874, 124, 808, 356, 922, 7, 142, 998, 614, 517, 748, 854, 986, 414, 37, 173, 420, 127, 731, 699, 726, 385, 39, 855, 420, 938, 535, 425, 882, 715, 92, 443, 999, 326, 543, 930, 111],
  #[968, 0, 0, 0, 86, 0, 1006, 683, 739, 300, 759, 4, 569, 711, 632, 701, 930, 100, 628, 941, 595, 121, 237, 207, 496, 283, 309, 451, 82, 55, 119, 488, 759, 559, 422, 364, 289, 143, 32, 720, 110, 130, 757, 886, 474, 219, 495, 107, 910, 76, 181, 1004, 631, 606],
  #[592, 0, 0, 0, 79, 0, 974, 269, 868, 512, 889, 26, 328, 680, 337, 482, 33, 267, 283, 953, 326, 215, 237, 517, 176, 557, 614, 862, 608, 760, 257, 419, 769, 497, 997, 957, 619, 1007, 927, 385, 521, 736, 475, 20, 526, 235, 632, 821, 228, 349, 754, 112, 270, 645],
  #[341, 0, 0, 0, 387, 0, 731, 301, 567, 74, 512, 399, 412, 366, 348, 964, 814, 289, 871, 331, 617, 761, 781, 151, 143, 79, 982, 326, 824, 349, 951, 353, 271, 159, 741, 850, 129, 550, 972, 141, 49, 611, 212, 65, 426, 903, 856, 709, 230, 617, 454, 496, 668, 603],
  #[499, 0, 0, 0, 531, 0, 341, 1000, 60, 971, 896, 561, 888, 812, 269, 246, 154, 856, 387, 747, 533, 564, 100, 283, 976, 337, 460, 448, 370, 646, 709, 349, 370, 253, 754, 628, 864, 980, 144, 629, 695, 392, 745, 946, 797, 909, 265, 65, 378, 245, 813, 415, 376, 86]
]
private def jacLit54_a1 : Matrix (Fin 54) (Fin 54) (ZMod 1009) := matOfNatArr jacLit54_a1_arr
private def invJac54_a1 : Matrix (Fin 54) (Fin 54) (ZMod 1009) := matOfNatArr invJac54_a1_arr

private lemma jacMatch_a1_b0 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 0 9 = true := by
  decide +kernel

private lemma jacMatch_a1_b1 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 9 9 = true := by
  decide +kernel

private lemma jacMatch_a1_b2 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 18 9 = true := by
  decide +kernel

private lemma jacMatch_a1_b3 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 27 9 = true := by
  decide +kernel

private lemma jacMatch_a1_b4 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 36 9 = true := by
  decide +kernel

private lemma jacMatch_a1_b5 :
    checkColRange (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) jacLit54_a1_arr 45 9 = true := by
  decide +kernel

private lemma jacMatch_a1 :
    ∀ i j : Fin 54, ext44to56DualCol (1 : ZMod 1009) (fun k => (witnessX0_a1 k : ZMod 1009)) j i =
      jacLit54_a1 i j := by
  intro i j
  by_cases h0 : j.val < 9
  · exact checkColRange_sound _ _ _ 0 9 jacMatch_a1_b0 j (by omega) h0 i
  · by_cases h1 : j.val < 18
    · exact checkColRange_sound _ _ _ 9 9 jacMatch_a1_b1 j (by omega) h1 i
    · by_cases h2 : j.val < 27
      · exact checkColRange_sound _ _ _ 18 9 jacMatch_a1_b2 j (by omega) h2 i
      · by_cases h3 : j.val < 36
        · exact checkColRange_sound _ _ _ 27 9 jacMatch_a1_b3 j (by omega) h3 i
        · by_cases h4 : j.val < 45
          · exact checkColRange_sound _ _ _ 36 9 jacMatch_a1_b4 j (by omega) h4 i
          · exact checkColRange_sound _ _ _ 45 9 jacMatch_a1_b5 j (by omega) (by omega) i

private lemma jacInv_a1 : jacLit54_a1 * invJac54_a1 = 1 :=
  checkInvNat_sound jacLit54_a1_arr invJac54_a1_arr (by decide +kernel)

/-- Full 54×54 real Jacobian determinant nonvanishing at the (F8) witness for `a = 1`. -/
theorem ext44to56_jacobian_det_ne_zero_a1 :
    MvPolynomial.eval (fun k => (witnessX0_a1 k : ℝ))
      (jacobianMatrix (ext44to56MvPoly (1 : ℝ))).det ≠ 0 := by
  have h := jacobian_det_ne_zero_of_mod1009_inv (1 : ℤ) witnessX0_a1
    jacLit54_a1 invJac54_a1 jacMatch_a1 jacInv_a1
  simpa using h

/-- **Unconditional Generic Finite Fibers for `44 → 56` (`a = 1`)** (p. 284–285):
There exists a nonzero polynomial `C : MvPolynomial (Fin 54) ℝ` whose nonzero locus is open and
dense in `ℝ^54`, and EVERY target `y` in that open dense locus has a finite real fiber under
`ext44to56Real 1` — with ZERO assumed finite-fiber hypotheses. -/
theorem ext44to56_generic_finite_fibers_a1 :
    ∃ C : MvPolynomial (Fin 54) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin 54 → ℝ | MvPolynomial.eval y C ≠ 0} ∧
      Dense {y : Fin 54 → ℝ | MvPolynomial.eval y C ≠ 0} ∧
      ∀ y : Fin 54 → ℝ, MvPolynomial.eval y C ≠ 0 →
        ({x : Fin 54 → ℝ | ext44to56Real (1 : ℝ) x = y}).Finite := by
  have h := generic_finite_fibers_of_jacobian_det_ne_zero (ext44to56MvPoly (1 : ℝ))
    ext44to56_jacobian_det_ne_zero_a1
  obtain ⟨C, hCne, hopen, hdense, hfin⟩ := h
  refine ⟨C, hCne, hopen, hdense, fun y hy => ?_⟩
  have hset : {x : Fin 54 → ℝ | ext44to56Real (1 : ℝ) x = y} =
      {x : Fin 54 → ℝ | (fun j => MvPolynomial.eval x (ext44to56MvPoly (1 : ℝ) j)) = y} := by
    ext x
    have hfun : ext44to56Real (1 : ℝ) x = (fun j => MvPolynomial.eval x (ext44to56MvPoly (1 : ℝ) j)) := by
      funext j; exact (eval_ext44to56MvPoly (1 : ℝ) x j).symm
    simp [hfun]
  rw [hset]
  exact hfin y hy

private def witnessX0_a2_arr : Array ℤ := #[1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -46, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def witnessX0_a2 : Fin 54 → ℤ := fun k => witnessX0_a2_arr.getD k.val 0
private def jacLit54_a2_arr : Array (Array ℕ) := #[
  #[1007, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0],
  #[524, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 1, 0, 14, 0, 0, 0, 1, 0, 995, 0, 0],
  #[0, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 0, 0, 1, 771, 0, 0],
  #[476, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 500, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 13, 1008, 0, 0],
  #[1, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 993, 813, 0],
  #[511, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 1, 0, 0, 0, 13, 0, 0, 0, 0, 1, 788, 704, 196],
  #[162, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 981, 610],
  #[670, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1005, 365, 168],
  #[521, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 1, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 874, 924],
  #[482, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 966, 688],
  #[1000, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 286, 292],
  #[534, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 153, 810],
  #[986, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1003, 904],
  #[661, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 736, 389],
  #[10, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 1, 661],
  #[498, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 757],
  #[670, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 977],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 583],
  #[1006, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1001],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 14, 2, 1, 1, 0, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 996, 507, 2, 1, 1, 0, 0, 365, 0, 0, 0, 0, 0, 0, 0, 0],
  #[898, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 503, 14, 0, 1, 1, 963, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 211, 996, 1, 0, 1, 0, 977, 0, 0, 0, 0, 0, 0, 0, 0],
  #[563, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 993, 12, 772, 0, 1, 0, 1, 425, 0, 0, 0, 0, 0, 0, 0, 0],
  #[624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 977, 12, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[747, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 785, 993, 0, 0, 0, 0, 991, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1008, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 789, 0, 0, 0, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0],
  #[275, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1001, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[460, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1005, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0],
  #[498, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 758, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[663, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def invJac54_a2_arr : Array (Array ℕ) := #[
  #[504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[72, 0, 0, 0, 932, 0, 998, 624, 1005, 40, 21, 203, 3, 531, 861, 558, 828, 909, 197, 950, 801, 30, 262, 40, 615, 114, 538, 450, 825, 757, 705, 841, 218, 55, 306, 3, 103, 829, 920, 639, 612, 330, 869, 193, 206, 813, 180, 635, 140, 635, 440, 79, 153, 767],
  #[554, 0, 0, 0, 303, 0, 775, 163, 370, 936, 150, 113, 958, 295, 622, 10, 884, 278, 235, 655, 921, 421, 903, 399, 59, 783, 491, 489, 450, 800, 363, 342, 495, 607, 361, 401, 585, 823, 821, 326, 123, 162, 331, 491, 13, 924, 146, 134, 356, 219, 714, 436, 262, 87],
  #[804, 0, 0, 0, 124, 0, 414, 31, 577, 474, 514, 696, 836, 416, 413, 987, 240, 965, 602, 291, 223, 37, 117, 687, 549, 598, 481, 227, 253, 561, 874, 839, 21, 515, 877, 433, 763, 857, 508, 623, 877, 536, 883, 586, 411, 230, 407, 402, 968, 852, 62, 35, 942, 774],
  #[562, 0, 0, 0, 608, 0, 651, 439, 86, 265, 642, 735, 717, 314, 302, 759, 927, 610, 968, 901, 581, 933, 39, 517, 688, 230, 875, 934, 912, 386, 860, 727, 808, 356, 546, 434, 456, 891, 785, 214, 885, 138, 237, 964, 869, 185, 933, 131, 603, 255, 245, 54, 627, 10],
  #[36, 0, 0, 0, 240, 0, 466, 843, 590, 350, 972, 862, 292, 189, 162, 695, 375, 850, 6, 322, 221, 712, 522, 290, 337, 504, 139, 271, 820, 92, 749, 367, 147, 972, 584, 207, 589, 285, 887, 570, 0, 378, 177, 940, 589, 259, 332, 985, 802, 697, 55, 407, 875, 325],
  #[370, 0, 0, 0, 583, 0, 121, 131, 177, 104, 369, 509, 543, 277, 329, 706, 459, 938, 763, 47, 377, 426, 556, 638, 52, 774, 632, 488, 724, 8, 893, 712, 346, 711, 340, 489, 831, 436, 681, 122, 693, 834, 363, 843, 994, 764, 992, 402, 240, 964, 487, 966, 226, 246],
  #[880, 0, 0, 0, 417, 0, 921, 394, 893, 227, 229, 548, 821, 692, 756, 804, 92, 202, 863, 868, 193, 950, 636, 56, 587, 100, 239, 653, 850, 210, 155, 658, 343, 714, 605, 176, 846, 685, 584, 181, 11, 278, 929, 868, 115, 688, 377, 859, 543, 946, 109, 408, 956, 181],
  #[695, 0, 0, 0, 882, 0, 762, 468, 133, 986, 992, 547, 670, 446, 1008, 869, 394, 1000, 553, 228, 623, 26, 280, 360, 794, 413, 367, 632, 452, 335, 721, 397, 114, 765, 839, 302, 727, 458, 601, 19, 147, 387, 37, 756, 577, 277, 23, 429, 618, 813, 777, 662, 754, 639],
  #[278, 0, 0, 0, 834, 0, 125, 203, 190, 695, 472, 587, 179, 253, 24, 901, 627, 253, 218, 119, 354, 964, 523, 509, 81, 110, 526, 896, 639, 422, 894, 15, 301, 917, 743, 604, 879, 83, 967, 32, 471, 811, 802, 349, 648, 470, 444, 23, 294, 890, 860, 467, 71, 360],
  #[340, 0, 0, 0, 292, 0, 590, 293, 561, 594, 210, 51, 408, 665, 1006, 93, 489, 259, 437, 909, 51, 28, 290, 488, 277, 398, 662, 790, 327, 785, 193, 450, 350, 232, 277, 15, 916, 137, 757, 115, 950, 9, 647, 744, 170, 947, 351, 53, 782, 334, 853, 655, 913, 357],
  #[14, 0, 0, 0, 21, 0, 864, 284, 576, 195, 931, 121, 630, 407, 535, 388, 889, 616, 572, 65, 323, 870, 286, 206, 465, 113, 575, 842, 522, 503, 435, 156, 988, 65, 743, 786, 146, 164, 696, 736, 176, 54, 64, 630, 2, 523, 493, 733, 678, 458, 742, 931, 280, 736],
  #[849, 0, 0, 0, 408, 0, 883, 237, 642, 414, 535, 265, 107, 427, 242, 229, 202, 303, 76, 326, 998, 233, 915, 434, 82, 311, 137, 135, 842, 542, 288, 444, 294, 740, 203, 351, 147, 360, 629, 116, 199, 549, 383, 199, 426, 988, 52, 154, 856, 488, 261, 502, 939, 857],
  #[791, 0, 0, 0, 828, 0, 768, 332, 890, 477, 576, 992, 944, 5, 552, 629, 458, 431, 989, 921, 270, 21, 462, 552, 927, 804, 550, 254, 354, 255, 947, 778, 358, 391, 488, 907, 195, 240, 24, 671, 372, 258, 685, 675, 778, 205, 934, 912, 502, 91, 3, 981, 936, 809],
  #[643, 0, 0, 0, 617, 0, 148, 441, 883, 616, 765, 548, 317, 447, 596, 487, 116, 257, 425, 716, 85, 827, 641, 590, 543, 18, 810, 232, 542, 384, 660, 560, 708, 114, 745, 355, 155, 2, 45, 704, 652, 962, 377, 165, 538, 265, 351, 652, 178, 395, 274, 155, 800, 553],
  #[922, 0, 0, 0, 783, 0, 474, 138, 813, 896, 715, 227, 585, 993, 731, 505, 856, 559, 453, 808, 271, 995, 700, 310, 604, 891, 527, 719, 68, 896, 365, 194, 534, 250, 214, 680, 855, 877, 133, 475, 422, 16, 816, 719, 577, 252, 985, 660, 34, 238, 778, 21, 493, 20],
  #[901, 0, 0, 0, 299, 0, 420, 815, 732, 943, 957, 589, 650, 366, 744, 150, 125, 450, 714, 523, 231, 797, 165, 182, 574, 318, 817, 7, 257, 940, 509, 988, 672, 590, 778, 396, 729, 82, 145, 377, 896, 856, 842, 648, 322, 800, 460, 663, 583, 864, 352, 106, 393, 85],
  #[341, 0, 0, 0, 1008, 0, 223, 582, 929, 297, 686, 187, 347, 708, 191, 545, 441, 508, 500, 770, 109, 154, 362, 414, 487, 694, 664, 534, 38, 211, 441, 69, 169, 351, 342, 246, 210, 744, 662, 319, 797, 620, 281, 484, 938, 947, 480, 574, 978, 789, 552, 964, 131, 620],
  #[512, 0, 0, 0, 43, 0, 30, 550, 642, 290, 72, 772, 134, 384, 688, 973, 994, 149, 842, 757, 463, 484, 951, 364, 140, 225, 51, 161, 539, 296, 699, 627, 19, 453, 543, 95, 705, 928, 41, 179, 669, 994, 601, 332, 803, 156, 703, 968, 909, 12, 199, 143, 486, 847],
  #[68, 0, 0, 0, 838, 0, 902, 161, 345, 408, 755, 636, 706, 279, 566, 668, 717, 714, 1005, 378, 747, 942, 435, 889, 222, 419, 973, 796, 421, 964, 323, 410, 537, 765, 781, 803, 89, 112, 894, 638, 302, 579, 112, 209, 252, 349, 85, 493, 334, 883, 785, 445, 352, 596],
  #[473, 0, 0, 0, 13, 0, 705, 399, 936, 989, 594, 654, 899, 750, 410, 430, 366, 503, 650, 399, 917, 577, 849, 407, 356, 296, 329, 244, 949, 511, 636, 564, 704, 739, 780, 54, 545, 505, 713, 971, 358, 674, 304, 859, 95, 300, 441, 404, 471, 296, 608, 198, 635, 452],
  #[298, 0, 0, 0, 213, 0, 87, 252, 876, 718, 989, 321, 216, 199, 356, 516, 898, 863, 882, 822, 781, 390, 717, 207, 681, 726, 757, 434, 9, 601, 721, 701, 552, 7, 174, 41, 962, 753, 712, 661, 153, 173, 626, 971, 657, 471, 893, 544, 68, 106, 714, 592, 881, 57],
  #[100, 0, 0, 0, 925, 0, 1005, 97, 599, 928, 601, 734, 545, 827, 698, 905, 531, 445, 930, 931, 906, 452, 802, 33, 494, 487, 63, 61, 59, 293, 999, 286, 407, 140, 962, 559, 855, 742, 267, 138, 741, 515, 428, 260, 375, 646, 522, 166, 356, 985, 585, 298, 576, 908],
  #[272, 0, 0, 0, 117, 0, 266, 258, 712, 796, 117, 516, 988, 688, 381, 383, 648, 143, 539, 492, 416, 575, 475, 404, 187, 358, 971, 472, 121, 651, 844, 134, 640, 30, 618, 718, 543, 648, 414, 28, 67, 393, 310, 922, 715, 66, 384, 357, 138, 19, 355, 875, 163, 157],
  #[767, 0, 0, 0, 592, 0, 771, 383, 627, 88, 339, 867, 593, 903, 934, 879, 35, 2, 463, 316, 635, 442, 689, 323, 81, 700, 304, 767, 460, 750, 833, 517, 702, 292, 29, 97, 546, 465, 563, 273, 82, 216, 340, 87, 735, 646, 217, 767, 343, 464, 4, 98, 167, 249],
  #[793, 0, 0, 0, 934, 0, 977, 658, 778, 600, 361, 53, 614, 69, 705, 157, 182, 232, 850, 799, 463, 684, 58, 843, 331, 361, 494, 483, 255, 207, 225, 878, 389, 605, 108, 330, 32, 122, 430, 376, 668, 273, 609, 249, 204, 404, 651, 489, 277, 304, 447, 447, 134, 555],
  #[229, 0, 0, 0, 312, 0, 176, 981, 939, 865, 35, 352, 250, 234, 246, 394, 661, 584, 117, 498, 355, 850, 914, 731, 795, 519, 129, 809, 428, 314, 978, 455, 496, 194, 377, 377, 717, 835, 564, 131, 35, 458, 141, 105, 268, 249, 943, 14, 722, 238, 605, 264, 395, 411],
  #[780, 0, 0, 0, 11, 0, 916, 123, 224, 358, 511, 315, 471, 402, 977, 605, 937, 153, 648, 784, 380, 780, 445, 243, 159, 348, 462, 684, 933, 175, 883, 628, 673, 409, 669, 941, 66, 672, 83, 555, 871, 357, 567, 1003, 213, 334, 156, 16, 708, 185, 169, 695, 799, 217],
  #[349, 0, 0, 0, 611, 0, 451, 556, 110, 920, 657, 61, 73, 428, 17, 617, 440, 299, 183, 229, 551, 556, 951, 568, 174, 567, 812, 761, 280, 617, 536, 629, 146, 415, 397, 403, 642, 6, 933, 967, 28, 718, 577, 305, 380, 422, 377, 835, 427, 267, 241, 858, 116, 289],
  #[568, 0, 0, 0, 173, 0, 78, 514, 196, 908, 221, 594, 168, 251, 316, 627, 18, 611, 756, 708, 457, 693, 852, 513, 265, 355, 973, 660, 361, 74, 566, 918, 708, 547, 861, 751, 950, 826, 310, 286, 351, 376, 820, 118, 520, 6, 878, 796, 480, 196, 29, 94, 328, 934],
  #[505, 0, 0, 0, 380, 0, 12, 604, 839, 942, 788, 648, 475, 633, 937, 402, 482, 821, 621, 933, 274, 226, 124, 438, 163, 669, 488, 697, 93, 972, 706, 174, 752, 580, 64, 5, 631, 879, 838, 63, 278, 923, 848, 558, 88, 884, 660, 756, 925, 901, 287, 289, 148, 612],
  #[526, 0, 0, 0, 33, 0, 780, 17, 768, 555, 237, 343, 658, 101, 936, 102, 244, 138, 437, 238, 81, 251, 633, 629, 285, 487, 273, 546, 123, 140, 940, 596, 713, 672, 738, 123, 247, 284, 174, 832, 358, 539, 64, 664, 791, 401, 770, 440, 90, 737, 808, 518, 410, 82],
  #[321, 0, 0, 0, 103, 0, 887, 982, 216, 40, 651, 871, 985, 843, 802, 79, 715, 992, 496, 136, 654, 396, 704, 619, 370, 128, 754, 665, 994, 700, 18, 758, 188, 794, 42, 736, 984, 271, 605, 420, 816, 884, 1, 976, 455, 219, 303, 623, 762, 433, 515, 213, 415, 803],
  #[976, 0, 0, 0, 21, 0, 237, 168, 806, 312, 799, 571, 384, 455, 574, 440, 405, 194, 498, 282, 642, 739, 707, 1000, 44, 890, 570, 289, 667, 441, 213, 246, 50, 601, 806, 845, 583, 702, 221, 802, 689, 675, 87, 863, 97, 787, 563, 943, 623, 682, 639, 768, 955, 988],
  #[111, 0, 0, 0, 216, 0, 259, 827, 845, 92, 364, 553, 39, 660, 90, 197, 600, 798, 563, 91, 315, 81, 818, 934, 239, 343, 931, 1002, 206, 728, 941, 305, 136, 333, 190, 627, 381, 930, 948, 632, 464, 644, 355, 163, 137, 515, 841, 693, 873, 404, 814, 912, 1007, 267],
  #[624, 0, 0, 0, 619, 0, 394, 189, 166, 591, 695, 145, 900, 783, 751, 58, 186, 295, 103, 516, 326, 65, 35, 321, 911, 258, 667, 767, 583, 41, 693, 579, 525, 984, 919, 484, 72, 691, 811, 888, 530, 957, 607, 409, 609, 684, 547, 898, 152, 801, 352, 104, 925, 278],
  #[554, 0, 0, 0, 848, 0, 817, 195, 371, 920, 752, 176, 286, 1001, 931, 812, 612, 61, 420, 780, 506, 42, 623, 23, 1005, 422, 308, 615, 370, 953, 16, 92, 807, 848, 338, 44, 626, 740, 981, 457, 20, 545, 485, 911, 831, 336, 547, 17, 673, 731, 588, 936, 626, 21],
  #[556, 0, 0, 0, 879, 0, 804, 63, 728, 197, 568, 721, 300, 261, 923, 692, 62, 771, 707, 172, 445, 358, 348, 107, 640, 86, 895, 592, 867, 350, 231, 193, 175, 328, 979, 834, 24, 903, 943, 296, 513, 319, 875, 809, 203, 228, 855, 972, 723, 267, 117, 371, 381, 760],
  #[162, 0, 0, 0, 848, 0, 173, 567, 498, 764, 67, 435, 682, 331, 235, 174, 558, 885, 309, 539, 978, 195, 105, 963, 715, 774, 992, 283, 740, 123, 61, 728, 566, 934, 739, 443, 216, 55, 415, 646, 581, 853, 812, 218, 818, 34, 632, 676, 453, 385, 35, 313, 748, 790],
  #[401, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 808, 0],
  #[198, 0, 0, 0, 944, 0, 402, 536, 364, 603, 284, 865, 150, 635, 966, 346, 31, 890, 858, 86, 727, 179, 174, 558, 320, 43, 952, 296, 938, 175, 620, 601, 592, 164, 994, 417, 12, 956, 976, 148, 761, 664, 942, 909, 606, 114, 932, 486, 866, 638, 58, 690, 490, 381],
  #[298, 0, 0, 0, 491, 0, 800, 77, 211, 406, 599, 410, 258, 681, 985, 738, 482, 685, 513, 635, 918, 492, 705, 441, 914, 553, 826, 804, 582, 768, 191, 948, 338, 279, 113, 871, 555, 94, 959, 824, 301, 829, 558, 229, 819, 288, 0, 477, 191, 851, 702, 781, 667, 525],
  #[551, 0, 0, 0, 381, 0, 420, 150, 650, 368, 101, 340, 776, 479, 93, 666, 280, 75, 966, 17, 925, 50, 163, 337, 673, 805, 92, 665, 675, 859, 254, 415, 426, 503, 50, 539, 234, 792, 487, 329, 765, 685, 761, 138, 794, 859, 357, 251, 889, 281, 940, 568, 35, 838],
  #[912, 0, 0, 0, 243, 0, 619, 917, 591, 202, 31, 271, 104, 612, 232, 410, 398, 750, 189, 367, 760, 591, 683, 407, 426, 46, 755, 58, 215, 13, 277, 669, 878, 159, 317, 596, 63, 339, 749, 141, 997, 97, 82, 205, 554, 873, 799, 591, 26, 359, 579, 889, 366, 842],
  #[549, 0, 0, 0, 516, 0, 713, 836, 668, 366, 103, 300, 59, 964, 80, 791, 771, 977, 948, 225, 258, 67, 988, 655, 740, 585, 469, 873, 173, 963, 401, 584, 151, 740, 132, 7, 7, 248, 53, 287, 15, 175, 269, 877, 361, 128, 184, 899, 108, 132, 958, 655, 501, 80],
  #[638, 0, 0, 0, 65, 0, 607, 473, 645, 406, 725, 144, 859, 374, 43, 663, 978, 119, 151, 923, 282, 830, 835, 451, 689, 966, 57, 713, 71, 834, 389, 408, 417, 845, 15, 592, 997, 53, 33, 861, 248, 345, 67, 100, 403, 895, 77, 523, 143, 371, 951, 319, 519, 629],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[639, 0, 1, 0, 595, 0, 220, 308, 802, 563, 389, 396, 748, 806, 172, 722, 708, 424, 299, 433, 299, 487, 42, 528, 489, 342, 654, 764, 611, 493, 113, 229, 453, 675, 590, 135, 351, 86, 139, 555, 96, 859, 591, 587, 993, 917, 829, 906, 678, 532, 876, 149, 189, 726],
  #[543, 0, 0, 1, 920, 0, 34, 1004, 791, 268, 138, 952, 23, 32, 466, 46, 553, 71, 107, 770, 471, 16, 994, 801, 766, 772, 71, 619, 495, 852, 505, 481, 541, 574, 179, 204, 541, 489, 849, 909, 217, 12, 508, 967, 186, 143, 326, 521, 442, 32, 231, 154, 901, 810],
  #[853, 0, 0, 0, 49, 1, 433, 259, 794, 559, 22, 604, 926, 835, 194, 488, 18, 914, 744, 1, 606, 481, 993, 711, 254, 592, 369, 116, 691, 500, 753, 579, 519, 805, 550, 989, 741, 329, 367, 220, 228, 568, 200, 610, 332, 121, 64, 836, 453, 719, 669, 204, 400, 841],
  #[581, 0, 0, 0, 945, 0, 419, 37, 565, 1006, 805, 302, 241, 372, 933, 565, 762, 299, 262, 490, 188, 710, 550, 296, 583, 545, 586, 914, 417, 381, 782, 655, 992, 153, 202, 940, 84, 906, 334, 456, 436, 712, 810, 880, 853, 975, 645, 964, 757, 724, 566, 860, 368, 790],
  #[767, 0, 0, 0, 681, 0, 930, 373, 696, 831, 61, 672, 823, 454, 714, 114, 676, 218, 200, 60, 793, 57, 492, 858, 80, 720, 554, 103, 892, 224, 46, 634, 144, 325, 392, 395, 247, 19, 882, 479, 154, 1, 651, 460, 189, 283, 219, 164, 192, 833, 523, 833, 242, 936],
  #[830, 0, 0, 0, 779, 0, 598, 580, 427, 127, 15, 974, 767, 79, 647, 110, 397, 739, 980, 487, 848, 326, 618, 36, 466, 143, 912, 234, 116, 1002, 803, 132, 45, 645, 938, 990, 268, 108, 360, 287, 963, 121, 498, 723, 762, 814, 181, 770, 166, 159, 987, 624, 503, 1008],
  #[183, 0, 0, 0, 220, 0, 192, 540, 999, 807, 820, 658, 557, 30, 798, 726, 631, 311, 569, 638, 542, 899, 467, 229, 323, 578, 26, 613, 846, 476, 412, 474, 907, 55, 892, 1007, 170, 84, 987, 434, 242, 583, 57, 648, 365, 991, 519, 599, 66, 153, 767, 122, 399, 461]
]
private def jacLit54_a2 : Matrix (Fin 54) (Fin 54) (ZMod 1009) := matOfNatArr jacLit54_a2_arr
private def invJac54_a2 : Matrix (Fin 54) (Fin 54) (ZMod 1009) := matOfNatArr invJac54_a2_arr

private lemma jacMatch_a2_b0 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 0 9 = true := by
  decide +kernel

private lemma jacMatch_a2_b1 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 9 9 = true := by
  decide +kernel

private lemma jacMatch_a2_b2 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 18 9 = true := by
  decide +kernel

private lemma jacMatch_a2_b3 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 27 9 = true := by
  decide +kernel

private lemma jacMatch_a2_b4 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 36 9 = true := by
  decide +kernel

private lemma jacMatch_a2_b5 :
    checkColRange (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) jacLit54_a2_arr 45 9 = true := by
  decide +kernel

private lemma jacMatch_a2 :
    ∀ i j : Fin 54, ext44to56DualCol (2 : ZMod 1009) (fun k => (witnessX0_a2 k : ZMod 1009)) j i =
      jacLit54_a2 i j := by
  intro i j
  by_cases h0 : j.val < 9
  · exact checkColRange_sound _ _ _ 0 9 jacMatch_a2_b0 j (by omega) h0 i
  · by_cases h1 : j.val < 18
    · exact checkColRange_sound _ _ _ 9 9 jacMatch_a2_b1 j (by omega) h1 i
    · by_cases h2 : j.val < 27
      · exact checkColRange_sound _ _ _ 18 9 jacMatch_a2_b2 j (by omega) h2 i
      · by_cases h3 : j.val < 36
        · exact checkColRange_sound _ _ _ 27 9 jacMatch_a2_b3 j (by omega) h3 i
        · by_cases h4 : j.val < 45
          · exact checkColRange_sound _ _ _ 36 9 jacMatch_a2_b4 j (by omega) h4 i
          · exact checkColRange_sound _ _ _ 45 9 jacMatch_a2_b5 j (by omega) (by omega) i

private lemma jacInv_a2 : jacLit54_a2 * invJac54_a2 = 1 :=
  checkInvNat_sound jacLit54_a2_arr invJac54_a2_arr (by decide +kernel)

/-- Full 54×54 real Jacobian determinant nonvanishing at the (F8) witness for `a = 2`. -/
theorem ext44to56_jacobian_det_ne_zero_a2 :
    MvPolynomial.eval (fun k => (witnessX0_a2 k : ℝ))
      (jacobianMatrix (ext44to56MvPoly (2 : ℝ))).det ≠ 0 := by
  have h := jacobian_det_ne_zero_of_mod1009_inv (2 : ℤ) witnessX0_a2
    jacLit54_a2 invJac54_a2 jacMatch_a2 jacInv_a2
  simpa using h

/-- **Unconditional Generic Finite Fibers for `44 → 56` (`a = 2`)** (p. 284–285):
There exists a nonzero polynomial `C : MvPolynomial (Fin 54) ℝ` whose nonzero locus is open and
dense in `ℝ^54`, and EVERY target `y` in that open dense locus has a finite real fiber under
`ext44to56Real 2` — with ZERO assumed finite-fiber hypotheses. -/
theorem ext44to56_generic_finite_fibers_a2 :
    ∃ C : MvPolynomial (Fin 54) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin 54 → ℝ | MvPolynomial.eval y C ≠ 0} ∧
      Dense {y : Fin 54 → ℝ | MvPolynomial.eval y C ≠ 0} ∧
      ∀ y : Fin 54 → ℝ, MvPolynomial.eval y C ≠ 0 →
        ({x : Fin 54 → ℝ | ext44to56Real (2 : ℝ) x = y}).Finite := by
  have h := generic_finite_fibers_of_jacobian_det_ne_zero (ext44to56MvPoly (2 : ℝ))
    ext44to56_jacobian_det_ne_zero_a2
  obtain ⟨C, hCne, hopen, hdense, hfin⟩ := h
  refine ⟨C, hCne, hopen, hdense, fun y hy => ?_⟩
  have hset : {x : Fin 54 → ℝ | ext44to56Real (2 : ℝ) x = y} =
      {x : Fin 54 → ℝ | (fun j => MvPolynomial.eval x (ext44to56MvPoly (2 : ℝ) j)) = y} := by
    ext x
    have hfun : ext44to56Real (2 : ℝ) x = (fun j => MvPolynomial.eval x (ext44to56MvPoly (2 : ℝ) j)) := by
      funext j; exact (eval_ext44to56MvPoly (2 : ℝ) x j).symm
    simp [hfun]
  rw [hset]
  exact hfin y hy


end Ch10Closure.PromotionFullRank

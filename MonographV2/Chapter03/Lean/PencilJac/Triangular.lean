module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Packed residue matrices. Triangular factors certify determinant
values without expanding the permutation formula. -/
@[expose] public section
namespace MultiplicationBudget.PencilJac
open Matrix
set_option maxHeartbeats 1000000

abbrev K101 := ZMod 101
abbrev Ix := Fin 31

def cell (a i j : ℕ) := (a >>> (7 * (i*31+j))) % 128
def entries (a : ℕ) : Matrix Ix Ix K101 := fun i j => (cell a i.val j.val : K101)

def prodEntry (a b i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prodEntry a b i j k + cell a i k * cell b k j

def diagProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => diagProd a k * cell a k k

lemma product_cast (a b i j : ℕ) : ∀ k,
    (prodEntry a b i j k : K101) =
      ∑ m : Fin k, (cell a i m.val : K101) * (cell b m.val j : K101)
  | 0 => by simp [prodEntry]
  | k+1 => by
    rw [prodEntry,Nat.cast_add,Nat.cast_mul,product_cast a b i j k,Fin.sum_univ_castSucc]
    rfl

lemma diagonal_cast (a : ℕ) : ∀ k,
    (diagProd a k : K101) = ∏ m : Fin k, (cell a m.val m.val : K101)
  | 0 => by simp [diagProd]
  | k+1 => by
    rw [diagProd,Nat.cast_mul,diagonal_cast a k,Fin.prod_univ_castSucc]
    rfl

theorem determinant_certificate (a b l u d : ℕ)
    (h : ∀ i j : Ix, prodEntry b a i j 31 % 101 = prodEntry l u i j 31 % 101)
    (hb : ∀ i j : Ix, j < i → cell b i j = 0)
    (hl : ∀ i j : Ix, i < j → cell l i j = 0)
    (hu : ∀ i j : Ix, j < i → cell u i j = 0)
    (db : diagProd b 31 % 101 = 1) (dl : diagProd l 31 % 101 = 1)
    (du : diagProd u 31 % 101 = d) : (entries a).det = (d : K101) := by
  have eq : entries b * entries a = entries l * entries u := by
    ext i j
    have t := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h i j)
    rw [product_cast,product_cast] at t
    exact t
  have upper (v : ℕ) (hv : ∀ i j : Ix, j < i → cell v i j = 0) :
      (entries v).det = (diagProd v 31 : K101) := by
    have hs : (entries v).IsUpperTriangular := fun i j hij => by
      change (cell v i j : K101) = 0
      rw [hv i j hij,Nat.cast_zero]
    rw [det_of_isUpperTriangular hs,diagonal_cast]
    rfl
  have lower : (entries l).IsLowerTriangular := fun i j hij => by
    change (cell l i j : K101) = 0
    rw [hl i j hij,Nat.cast_zero]
  have leq : (entries l).det = (diagProd l 31 : K101) := by
    rw [det_of_isLowerTriangular _ lower,diagonal_cast]
    rfl
  have hm := congrArg Matrix.det eq
  have cast (x y : ℕ) (hx : x % 101 = y) : (x : K101) = (y : K101) := by
    rw [←hx,ZMod.natCast_mod]
  rw [det_mul,det_mul,upper _ hb,upper _ hu,leq,cast _ _ db,cast _ _ dl,cast _ _ du,
    Nat.cast_one,one_mul,one_mul] at hm
  exact hm

#print axioms determinant_certificate
end MultiplicationBudget.PencilJac

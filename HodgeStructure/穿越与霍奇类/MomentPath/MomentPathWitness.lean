import MomentPathExact

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

open Polynomial
variable {K : Type*} [Field K]

def line (d : Fin n → K) (B : Sq K n) (t : K) := diagonal d + t • B

def param (d : Fin n → K) (B : Sq K n) : Sq K[X] n :=
  Matrix.of fun i j => C (diagonal d i j) + X * C (B i j)

def columns (d : Fin n → K) (B : Sq K n) : Sq K[X] n :=
  Matrix.of fun i j => ∑ l, (param d B ^ j.val) i l

def witness (d : Fin n → K) (B : Sq K n) : K[X] := (columns d B).det

theorem at_point (d : Fin n → K) (B : Sq K n) (t : K) :
    (param d B).map (evalRingHom t) = line d B t := by
  ext i j
  simp [param,line,smul_eq_mul]
  exact mul_comm ..

theorem columns_value (d : Fin n → K) (B : Sq K n) (t : K) :
    (evalRingHom t).mapMatrix (columns d B) = orbit (line d B t) 1 n := by
  change (columns d B).map (evalRingHom t) = _
  ext i j
  rw [Matrix.map_apply,columns,Matrix.of_apply,map_sum]
  change _ = (line d B t ^ j.val *ᵥ (1 : Fin n → K)) i
  simp only [Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
  apply Finset.sum_congr rfl
  intro k _
  have h := Matrix.map_pow (param d B) (evalRingHom t) j.val
  rw [at_point] at h
  exact congrArg (fun D => D i k) h

theorem read_witness (d : Fin n → K) (B : Sq K n) (t : K) :
    (witness d B).eval t = (orbit (line d B t) 1 n).det := by
  change evalRingHom t (columns d B).det = _
  rw [RingHom.map_det, columns_value]

theorem initial (d : Fin n → K) (B : Sq K n) :
    orbit (line d B 0) 1 n = vandermonde d := by
  ext i j
  change (line d B 0 ^ j.val *ᵥ (1 : Fin n → K)) i = d i ^ j.val
  simp [line,diagonal_pow,Matrix.mulVec,dotProduct,diagonal_apply]

theorem witness_ne {d : Fin n → K} (hd : Function.Injective d) (B : Sq K n) :
    witness d B ≠ 0 := by
  intro he
  have hh := read_witness d B 0
  rw [he, Polynomial.eval_zero,initial] at hh
  exact (det_vandermonde_ne_zero_iff.mpr hd) hh.symm

theorem generic {d : Fin n → K} (hd : Function.Injective d) (B : Sq K n) :
    ∃ t₀ : Finset K, ∀ t ∉ t₀, IsUnit (orbit (line d B t) 1 n) := by
  classical
  refine ⟨(witness d B).roots.toFinset,?_⟩
  intro t ht
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← read_witness]
  intro he
  exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (witness_ne hd B)).mpr he))

end MomentPath

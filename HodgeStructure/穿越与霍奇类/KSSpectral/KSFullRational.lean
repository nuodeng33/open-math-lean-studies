import KSFullAxes
import KSFullObservable

namespace KSFull
open Finset
open scoped Matrix

abbrev QMat := Matrix C C ℚ

def rational : Mat →+* QMat := (Int.castRingHom ℚ).mapMatrix
def eqAxis (i : Axis) := rational (E i)

theorem rational_apply (M : Mat) (i j : C) : rational M i j = (M i j : ℚ) := rfl

theorem rational_smul (s : ℤ) (A : Mat) :
    rational (s • A) = (s:ℚ) • rational A := by
  ext i j
  simp only [rational_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_mul]

theorem rational_trace (A : Mat) : (rational A).trace = (A.trace:ℚ) := by
  simp only [Matrix.trace,Matrix.diag_apply,rational_apply,Int.cast_sum]

theorem rational_transpose (A : Mat) : rational Aᵀ = (rational A)ᵀ := rfl

theorem qsquare (i : Axis) : eqAxis i * eqAxis i = (eps i:ℚ) • (1:QMat) := by
  rw [eqAxis,←map_mul,eSquare,rational_smul,map_one]

theorem qanti (i j : Axis) (h : i ≠ j) :
    eqAxis i * eqAxis j = -(eqAxis j * eqAxis i) := by
  rw [eqAxis,eqAxis,←map_mul,←map_mul,eAnti _ _ h,map_neg]

theorem qtrace (i j : Axis) :
    (eqAxis i * eqAxis j).trace = if i = j then (eps i:ℚ) * 32 else 0 := by
  rw [eqAxis,eqAxis,←map_mul,rational_trace,eTrace]
  split <;> norm_num

def pairing (A B : QMat) := (A * B).trace / 32

theorem pairAxis (i j : Axis) :
    pairing (eqAxis i) (eqAxis j) = if i = j then (eps i:ℚ) else 0 := by
  rw [pairing,qtrace]
  split <;> ring

theorem pairAdd (A B D : QMat) : pairing (A+B) D = pairing A D + pairing B D := by
  simp only [pairing, add_mul, Matrix.trace_add, add_div]

theorem pairRight (A B D : QMat) : pairing A (B+D) = pairing A B + pairing A D := by
  simp only [pairing, mul_add, Matrix.trace_add, add_div]

theorem pairScale (t : ℚ) (A B : QMat) : pairing (t • A) B = t * pairing A B := by
  simp only [pairing, smul_mul_assoc, Matrix.trace_smul,smul_eq_mul, mul_div_assoc]

theorem pairScaleRight (t : ℚ) (A B : QMat) : pairing A (t • B) = t * pairing A B := by
  simp only [pairing, mul_smul_comm, Matrix.trace_smul,smul_eq_mul, mul_div_assoc]

def qProject : QMat →ₗ[ℚ] QMat where
  toFun A := ∑ i, ((eps i:ℚ) * pairing (eqAxis i) A) • eqAxis i
  map_add' := by intro A B; simp only [pairRight,mul_add,add_smul,sum_add_distrib]
  map_smul' := by
    intro t A
    simp only [pairScaleRight, RingHom.id_apply,smul_sum,smul_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_assoc,mul_comm (eps i:ℚ),mul_assoc]

theorem qprojApply (A : QMat) :
    qProject A = ∑ i, ((eps i:ℚ) * pairing (eqAxis i) A) • eqAxis i := rfl

theorem qprojAxis (i : Axis) : qProject (eqAxis i) = eqAxis i := by
  have hi : (eps i:ℚ) * eps i = 1 := by exact_mod_cast epsSq i
  simp only [qprojApply,pairAxis,mul_ite,mul_zero,ite_smul,zero_smul,
    sum_ite_eq',mem_univ,ite_true,hi,one_smul]

theorem qprojId (A : QMat) : qProject (qProject A) = qProject A := by
  rw [qprojApply A,map_sum]
  simp only [map_smul,qprojAxis]

def actual : KSClifford.System ℚ Axis C where
  χ := rational chi
  dual := rational dual
  inverse := by rw [←map_mul,mulDual,map_one]
  inverse' := by rw [←map_mul,dualMul,map_one]
  skew := by rw [←rational_transpose,skewChi,map_neg]
  E := eqAxis
  ν := fun i => (eps i:ℚ)
  nz := by
    intro i
    have h : (eps i:ℚ) * eps i = 1 := by exact_mod_cast epsSq i
    intro q
    rw [q] at h
    norm_num at h
  sq := qsquare
  anti := qanti
  compat := by
    intro i
    change (rational (E i) * rational chi)ᵀ = - (rational (E i) * rational chi)
    rw [←map_mul,E,Matrix.mul_assoc,dualMul,mul_one,←rational_transpose,skewP,map_neg]

theorem actualP (i : Axis) : actual.P i = rational (P i) := by
  change rational (E i) * rational chi = _
  rw [←map_mul,E,Matrix.mul_assoc,dualMul,mul_one]

theorem actualInv (i : Axis) : (actual.ν i)⁻¹ = (eps i : ℚ) := by
  have h : actual.ν i * (eps i : ℚ) = 1 := by
    change (eps i:ℚ) * (eps i:ℚ) = _
    exact_mod_cast epsSq i
  exact inv_eq_of_mul_eq_one_right h

end KSFull

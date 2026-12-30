import KSFullDecode
import Mathlib.Tactic.Module

namespace KSFull
open Finset

def keep : Fin 7 → Axis := ![1,2,4,5,6,7,8]

def pos (d : ℚ) : QMat := ((d+1)/2) • eqAxis 0 + ((d-1)/2) • eqAxis 3
def companion (d : ℚ) : QMat := ((d-1)/2) • eqAxis 0 + ((d+1)/2) • eqAxis 3

def eV (d : ℚ) : Fin 8 → QMat := Fin.cons (companion d) (eqAxis ∘ keep)
def nuV (d : ℚ) : Fin 8 → ℚ := Fin.cons (-d) (fun i => (eps (keep i):ℚ))

theorem keepProps : (∀ i, keep i ≠ 0 ∧ keep i ≠ 3) ∧
    (∀ i j, keep i = keep j → i = j) := by decide +kernel

theorem nuV_ne {d : ℚ} (hd : d ≠ 0) (i : Fin 8) : nuV d i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [nuV] using hd
  · have h : eps (keep j) ≠ 0 := by
      intro he
      have q := epsSq (keep j)
      rw [he] at q
      norm_num at q
    simp [nuV,h]

theorem pairPos (d : ℚ) : pairing (pos d) (pos d) = d := by
  simp only [pos,pairAdd,pairRight,pairScale,pairScaleRight,pairAxis]
  norm_num [show eps 0 = 1 by decide,show eps 3 = -1 by decide]
  ring

theorem pairComp (d : ℚ) : pairing (companion d) (companion d) = -d := by
  simp only [companion,pairAdd,pairRight,pairScale,pairScaleRight,pairAxis]
  norm_num [show eps 0 = 1 by decide,show eps 3 = -1 by decide]
  ring

theorem pairMixed (d : ℚ) : pairing (pos d) (companion d) = 0 := by
  simp only [pos,companion,pairAdd,pairRight,pairScale,pairScaleRight,pairAxis]
  norm_num [show eps 0 = 1 by decide,show eps 3 = -1 by decide]
  ring

theorem pairComm (A B : QMat) : pairing A B = pairing B A := by
  rw [pairing,pairing,Matrix.trace_mul_comm]

theorem pairLoose (d : ℚ) (i : Fin 7) : pairing (companion d) (eqAxis (keep i)) = 0 := by
  have a := keepProps.1 i
  simp [companion,pairAdd,pairScale,pairAxis,Ne.symm a.1,Ne.symm a.2]

theorem pairV (d : ℚ) (i j : Fin 8) :
    pairing (eV d i) (eV d j) = if i = j then nuV d i else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
  · simp [eV,nuV,pairComp]
  · simp [eV,pairLoose,Ne.symm (Fin.succ_ne_zero _)]
  · rw [pairComm]
    simp [eV,pairLoose]
  · have b (k l : Fin 7) : keep k = keep l ↔ k = l := ⟨keepProps.2 _ _, congrArg keep⟩
    simp [eV,nuV,pairAxis,b]

theorem pairVPos (d : ℚ) (i : Fin 8) : pairing (pos d) (eV d i) = 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [eV,pairMixed]
  · have a := keepProps.1 k
    simp [eV,pos,pairAdd,pairScale,pairAxis,Ne.symm a.1,Ne.symm a.2]

theorem qprojV (d : ℚ) (i : Fin 8) : qProject (eV d i) = eV d i := by
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp [eV,companion,map_smul,qprojAxis]

theorem qprojPos (d : ℚ) : qProject (pos d) = pos d := by
  simp [pos,map_smul,qprojAxis]

theorem antiAxis (i j : Axis) : eqAxis i * eqAxis j + eqAxis j * eqAxis i =
    (2 * pairing (eqAxis i) (eqAxis j)) • (1 : QMat) := by
  by_cases h : i = j
  · subst j
    rw [qsquare,pairAxis,ite_eq_left rfl,mul_smul,two_smul]
  rw [qanti _ _ h,pairAxis,ite_eq_right h]
  simp

theorem antiFull (x y : QMat) (hx : qProject x = x) (hy : qProject y = y) :
    x*y + y*x = (2 * pairing x y) • (1 : QMat) := by
  have h (A : QMat) (ha : qProject A = A) (i : Axis) :
      A * eqAxis i + eqAxis i * A = (2 * pairing A (eqAxis i)) • (1:QMat) := by
    rw [←ha,qprojApply]
    simp only [sum_mul,mul_sum,←sum_add_distrib,smul_mul_assoc,mul_smul_comm,
      ←smul_add,antiAxis,pairing,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
      div_eq_mul_inv,sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    ring
  rw [←hy,qprojApply]
  simp only [sum_mul,mul_sum,←sum_add_distrib,smul_mul_assoc,mul_smul_comm,
    ←smul_add,h _ hx,pairing,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    div_eq_mul_inv,sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

theorem eV_square (d : ℚ) (i : Fin 8) : eV d i * eV d i = nuV d i • (1:QMat) := by
  have h := antiFull _ _ (qprojV d i) (qprojV d i)
  rw [pairV, ite_eq_left rfl,mul_smul,two_smul] at h
  ext a b
  have z := congrFun (congrFun h a) b
  simp only [Matrix.add_apply] at z
  rw [← two_mul,← two_mul] at z
  exact mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) z

theorem eV_anti (d : ℚ) (i j : Fin 8) (h : i ≠ j) :
    eV d i * eV d j = -(eV d j * eV d i) := by
  have h' := antiFull _ _ (qprojV d i) (qprojV d j)
  rw [pairV,ite_eq_right h,mul_zero,zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

end KSFull

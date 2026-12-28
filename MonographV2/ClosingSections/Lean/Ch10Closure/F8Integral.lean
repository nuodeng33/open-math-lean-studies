import Ch10Closure.IsolatedGapModel
import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Polynomial.Div

/-! At the witness in (F8) the numerator left in w is k itself.
Thus every column has integral coefficients before reduction. -/
namespace Ch10Closure.F8Transfer
open Polynomial Ch10Closure.IsolatedGapModel
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 12000
variable {R S : Type} [CommRing R] [CommRing S]

def g (k : ℕ) (a : R) := 1 + ((k-1 : ℕ) : R) * dVal k a 1 + (k:R)

def H (k : ℕ) (a : R) : R[X] :=
  X^8 + C (uVal k a 1)*X^6 + X^5 + C (uVal k a 1+1)*X^3

def T (k : ℕ) (a : R) : R[X] := H k a * LPoly k a 1

def D (k : ℕ) (a : R) : R[X] :=
  T k a + 1 + X + C 2*X^2 + X^4 + H k a

def Q (k : ℕ) (a : R) : R[X] :=
  let n := 12*k-4
  X^n + X^(n-2) + X^(n-3) + C (g k a)*X^(n-5) + X^11 + X^8 + X^2 + X

def columns (k : ℕ) (a : R) : List R[X] :=
  [1,X,X^2,X^4,H k a,T k a * H k a] ++
    (if k == 4 then [T k a * T k a] else []) ++
    [Q k a,Q k a * X,Q k a * X^2,Q k a * X^4,Q k a * H k a]

def matrix (N k : ℕ) (a : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => (((columns k a).getD j.val 0) %ₘ D k a).coeff i.val

theorem H_spec {k : ℕ} (ik a : R) (hk : (k:R)*ik = 1) :
    HPoly k ik a 1 (g k a) = H k a := by
  have eq : wVal k ik a 1 (g k a) = uVal k a 1 + 1 := by
    rw [wVal,g,show 1 + ((k-1 : ℕ) : R)*dVal k a 1 + (k:R) - 1 -
      ((k-1 : ℕ) : R)*dVal k a 1 = k by ring,hk]
  rw [HPoly,eq,H]

theorem D_spec {k : ℕ} (ik a : R) (hk : (k:R)*ik = 1) :
    DPoly k ik a 1 (g k a) ![1,1,2,1,1] = D k a := by
  simp [DPoly,TPoly,H_spec ik a hk,D,T]

theorem D_monic (k : ℕ) (a : ℤ) : (D k a).Monic := by
  apply Polynomial.monic_of_degree_le 12
  · unfold D T H LPoly
    compute_degree!
  unfold D T H LPoly
  compute_degree!

theorem map_H (f : R →+* S) (k : ℕ) (a : R) :
    (H k a).map f = H k (f a) := by
  simp [H,uVal]

theorem map_T (f : R →+* S) (k : ℕ) (a : R) :
    (T k a).map f = T k (f a) := by
  rw [T,Polynomial.map_mul,map_H,map_LPoly,map_one,T]

theorem map_D (f : R →+* S) (k : ℕ) (a : R) :
    (D k a).map f = D k (f a) := by
  simp [D,map_T,map_H,map_ofNat]

theorem map_Q (f : R →+* S) (k : ℕ) (a : R) :
    (Q k a).map f = Q k (f a) := by
  simp [Q,g,dVal]

theorem map_columns (f : R →+* S) (k : ℕ) (a : R) :
    (columns k a).map (Polynomial.map f) = columns k (f a) := by
  by_cases hk : k=4 <;> simp [columns,hk,map_H,map_Q,map_T]

theorem map_entry (f : R →+* S) (k : ℕ) (a : R) (i : ℕ) :
    ((columns k a).getD i 0).map f = (columns k (f a)).getD i 0 := by
  have E := List.getD_map (l:=columns k a) (d:=0) (n:=i) (Polynomial.map f)
  rw [map_columns,Polynomial.map_zero] at E
  exact E.symm

theorem map_matrix (f : ℤ →+* S) (N k : ℕ) (a : ℤ) :
    f.mapMatrix (matrix N k a) = matrix N k (f a) := by
  ext i j
  change f ((((columns k a).getD j.val 0) %ₘ D k a).coeff i.val) = _
  rw [← Polynomial.coeff_map,Polynomial.map_modByMonic f (D_monic k a),map_D,map_entry]
  rfl

theorem map_det (f : ℤ →+* S) (N k : ℕ) (a : ℤ) :
    f (matrix N k a).det = (matrix N k (f a)).det := by
  rw [RingHom.map_det,map_matrix]

theorem transfer {N k : ℕ} (a : ℤ)
    (h : (matrix N k (a : ZMod 1009)).det ≠ 0) :
    (matrix N k (a : ℝ)).det ≠ 0 := by
  intro he
  apply h
  have hint : (matrix N k a).det = 0 := by
    have t := map_det (Int.castRingHom ℝ) N k a
    have hu : ((matrix N k a).det : ℝ) = 0 := t.trans he
    exact_mod_cast hu
  have hm := map_det (Int.castRingHom (ZMod 1009)) N k a
  rw [hint,map_zero] at hm
  exact hm.symm

#print axioms transfer
end
end Ch10Closure.F8Transfer

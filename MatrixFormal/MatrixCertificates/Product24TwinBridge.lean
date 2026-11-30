import MatrixCertificates.Product24TwinModel
import MatrixCertificates.Product24Twins

namespace MultiplicationBudget.Product24Twins
open Rank32
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Ordered factors for the conjugate chart. Four middle coordinates give the
common part and the next four give the coefficient of the chosen square root of −1. -/
def orderedWeights {K : Type*} [CommRing K] (i : K) (w : Fin 35 → K) (k : Fin 35) : K :=
  match k.val with
  | 11 => w 11 + i*w 15
  | 12 => w 12 + i*w 16
  | 13 => w 13 + i*w 17
  | 14 => w 14 + i*w 18
  | 15 => w 11 - i*w 15
  | 16 => w 12 - i*w 16
  | 17 => w 13 - i*w 17
  | 18 => w 14 - i*w 18
  | _ => w k

theorem scaled_split_wire {K : Type*} [CommRing K] (w : Fin 35 → K) (x : K) :
    scaled false 1 w x = wire .product24 w x := by
  simp only [scaled, wire, Bool.false_eq_true, if_false, one_mul, add_assoc]

private theorem ordered_gate {K : Type*} [CommRing K] (i : K) (hi : i^2 = -1)
    (w : Fin 35 → K) (x a b c d : K) :
    (d+(w 11+i*w 15)*x+(w 12+i*w 16)*a+(w 13+i*w 17)*b+(w 14+i*w 18)*c) *
      (d+(w 11-i*w 15)*x+(w 12-i*w 16)*a+(w 13-i*w 17)*b+(w 14-i*w 18)*c) =
    (d+(w 11*x+w 12*a+w 13*b+w 14*c))*(d+(w 11*x+w 12*a+w 13*b+w 14*c))+
      (w 15*x+w 16*a+w 17*b+w 18*c)*(w 15*x+w 16*a+w 17*b+w 18*c) := by
  let h := d+(w 11*x+w 12*a+w 13*b+w 14*c)
  let v := w 15*x+w 16*a+w 17*b+w 18*c
  calc
    _ = h*h-i^2*(v*v) := by dsimp only [h,v]; ring
    _ = _ := by simp [hi,h,v]

/-- Both ordered native factors multiply to the sum-of-squares gate. -/
theorem scaled_twist_wire {K : Type*} [CommRing K] (i : K) (hi : i^2 = -1)
    (w : Fin 35 → K) (x : K) :
    scaled true 1 w x = wire .product24 (orderedWeights i w) x := by
  dsimp [scaled, wire, orderedWeights]
  simp only [one_mul, ordered_gate i hi]
  simp only [add_assoc]

open private octic twelfth firstHalf from MatrixCertificates.Product24Twins in
theorem scaled_origin_target {K : Type*} [Field K] [CharZero K] (t : Bool) (x : K) :
    scaled t 16 (fun j => (num t j : K)) x = 16 * target (256*x) := by
  cases t <;> dsimp [scaled, num, twistOrigin, splitOrigin, target, octic, twelfth, firstHalf] <;> ring

open Polynomial in
private structure DegreeBound (K : Type*) [Semiring K] where
  poly : K[X]
  cap : ℕ
  bound : poly.natDegree ≤ cap

namespace DegreeBound
open Polynomial
variable {K : Type*} [Semiring K]

private noncomputable instance : One (DegreeBound K) := ⟨⟨1, 0, by simp⟩⟩
private noncomputable instance : Add (DegreeBound K) := ⟨fun p q =>
  ⟨p.poly+q.poly, max p.cap q.cap, (natDegree_add_le ..).trans (max_le_max p.bound q.bound)⟩⟩
private noncomputable instance : Mul (DegreeBound K) := ⟨fun p q =>
  ⟨p.poly*q.poly, p.cap+q.cap, (natDegree_mul_le ..).trans (Nat.add_le_add p.bound q.bound)⟩⟩

end DegreeBound

private structure DegreeCap where
  n : ℕ
  deriving DecidableEq

private instance : One DegreeCap := ⟨⟨0⟩⟩
private instance : Add DegreeCap := ⟨fun a b => ⟨max a.n b.n⟩⟩
private instance : Mul DegreeCap := ⟨fun a b => ⟨a.n + b.n⟩⟩

private theorem final_cap (t : Bool) : (scaled t (1 : DegreeCap) (fun _ => 1) ⟨1⟩).n = 32 := by
  cases t <;> decide +kernel

/-- In each real form the final gate has degree at most 32. -/
theorem scaled_degree {K : Type*} [Semiring K] (t : Bool) (w : Fin 35 → K) :
    (scaled t 1 (Polynomial.C ∘ w) Polynomial.X).natDegree ≤ 32 := by
  let co (k : Fin 35) : DegreeBound K := ⟨Polynomial.C (w k), 0, by simp⟩
  let x : DegreeBound K := ⟨Polynomial.X, 1, Polynomial.natDegree_X_le⟩
  have h := scaled_map t DegreeBound.poly (fun _ _ => rfl) (fun _ _ => rfl) 1 co x
  change (scaled t 1 co x).poly = scaled t 1 (Polynomial.C ∘ w) Polynomial.X at h
  let capOf (p : DegreeBound K) : DegreeCap := ⟨p.cap⟩
  have hc := scaled_map t capOf (fun _ _ => rfl) (fun _ _ => rfl) 1 co x
  have cap : (scaled t 1 co x).cap = 32 := by
    change (capOf (scaled t 1 co x)).n = 32
    rw [hc]
    exact final_cap t
  simpa only [h, cap] using (scaled t 1 co x).bound

end MultiplicationBudget.Product24Twins

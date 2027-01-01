import TwinPulse

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R] {L d m k l : ℕ}
variable {P Q : Matrix (Fin 2) (Fin 2) R[X]}

def vary (W H : Sq R L) : ℕ → Sq R L
  | 0 => 0
  | j+1 => vary W H j * W + W^j * H

theorem vary_tr (W H : Sq R L) (d c : ℕ) :
    Matrix.trace (vary W H d * W^(c+1)) =
       (d:R)*Matrix.trace (H * W^(d+c)) := by
  induction d generalizing c with
  | zero => simp [vary]
  | succ d ih =>
    rw [vary,add_mul,Matrix.trace_add,mul_assoc,←pow_succ',ih,mul_assoc,
      Matrix.trace_mul_comm (W^d),mul_assoc,←pow_add,
      show c+1+d=d+(c+1) by omega, show d+1+c=d+(c+1) by omega,Nat.cast_succ]
    ring

theorem step_tr (H : Sq R L) (h : d<L) (hf : ∀ i j, j.2.val+1<L → H i j=0)
    (hz : ∀ i, H (i,⟨L-d-1,by omega⟩) (i,⟨L-1,by omega⟩) = -(P i i).coeff 1) :
    Matrix.trace (vary (shift R L 1) H d * shift R L 1) = -(d:R)*signal P := by
  have e := vary_tr (shift R L 1) H d 0
  rw [Nat.add_zero,pow_one,Nat.add_zero] at e
  rw [e,shift_end H h hf,Fin.sum_univ_two,hz,hz]
  unfold signal
  ring

theorem step_nonzero [IsDomain R] [CharZero R] (p : Pair m k l P Q)
    (H : Sq R L) (h : d<L) (hd : 0<d) (hf : ∀ i j, j.2.val+1<L → H i j=0)
    (hz : ∀ i, H (i,⟨L-d-1,by omega⟩) (i,⟨L-1,by omega⟩) = -(P i i).coeff 1) :
    Matrix.trace (vary (shift R L 1) H d * shift R L 1) ≠ 0 := by
  rw [step_tr H h hf hz]
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) p.2.2.2.2.1

end TwinShift

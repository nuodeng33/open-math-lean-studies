import JordanFrameStalk

namespace JordanFrame

variable {L d m s : ℕ} {R : Type*} [CommRing R]

def pulse (L d i : ℕ) := if i+1 = L then L-d-1 else L

theorem pulse_safe : Stays L (pulse L d) := by
  intro i hi
  unfold pulse
  split_ifs <;> omega

theorem pulse_unit (h : d<L) (hd : 0<d) :
    Matrix.trace (graph R L (pulse L d) * graph R L (move L L 1)^d) = 1 := by
  rw [move_power R le_rfl,chain_law R pulse_safe,Matrix.trace]
  let i : Fin L := ⟨L-d-1,by omega⟩
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diag_apply,entry,ite_eq_left]
    simp only [Function.comp_apply,move,pulse,i]
    split_ifs <;> omega
  · intro j _ hj
    rw [Matrix.diag_apply,entry,ite_eq_right]
    simp only [Function.comp_apply,move,pulse]
    have e : j.val ≠ L-d-1 := fun u => hj (Fin.ext u)
    split_ifs <;> omega
  · simp

theorem deriv_trace (W H : Sq R L) (d l : ℕ) :
    Matrix.trace (deriv W H d * W^l) = (d:R)*Matrix.trace (H*W^(d-1+l)) := by
  induction d generalizing l with
  | zero => simp [deriv]
  | succ d ih =>
    rw [deriv,add_mul,Matrix.trace_add,mul_assoc,← pow_succ',ih,
      mul_assoc,Matrix.trace_mul_comm (W^d),mul_assoc,← pow_add,Nat.succ_sub_one,
      Nat.cast_succ,Nat.add_comm l d]
    by_cases h : d=0
    · simp [h]
    · rw [show d-1+(l+1) = d+l by omega]
      ring

theorem trigger (h : d<L) (hd : 0<d) (c : R) :
    let W := graph R L (move L L 1)
    let H := c • graph R L (pulse L d)
    Matrix.trace (deriv W H d * W) = (d:R)*c := by
  intro W H
  have x := deriv_trace W H d 1
  rw [pow_one,Nat.sub_add_cancel hd] at x
  rw [x]
  unfold W H
  rw [Matrix.smul_mul,Matrix.trace_smul,pulse_unit h hd,smul_eq_mul,mul_one]

theorem nonzero_trigger [IsDomain R] [CharZero R] {z : R} (h : d<L)
    (hd : 0<d) (hz : z^s ≠ 1) :
    let W := graph R L (move L L 1)
    let H := (∑ i ∈ Finset.range s, z^i) • graph R L (pulse L d)
    Matrix.trace (deriv W H d * W) ≠ 0 := by
  dsimp only
  rw [trigger h hd]
  exact trace_nonzero hz hd

end JordanFrame

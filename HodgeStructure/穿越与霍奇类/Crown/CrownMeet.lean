import CrownFill
import CrestUpper

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h r : ℕ} {M : Ideal ℤ[X]}

theorem attain (hh : 0 < h) (hr : below h r) (hn : 0 < r)
    (hM : M.IsMaximal) (hc : (meets h M).card = r+1) :
    ∃ p q j : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < q ∧ h = q * p^r ∧ j ∈ signs q ∧
      j ∈ meets h M ∧ p*j ∈ meets h M := by
  let _ := Ideal.Quotient.field M
  let f := Ideal.Quotient.mk M
  have hs : meets h M ⊆ signs h := fun _ e => (meets_iff.mp e).1
  obtain ⟨p,hp,ho,j,ha⟩ := all_orders hh hr hs hc hn (x := f X) (fun i hi =>
    (root_int f i).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (meets_iff.mp hi).2))
  have hj : j ∈ meets h M := by simpa using ha 0 (Nat.zero_le _)
  have hjp : p*j ∈ meets h M := by simpa using ha 1 hn
  have hd := ((signs_iff hh).mp (hs (ha r le_rfl))).1
  have hw : p^r ∣ h :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr ho).pow_left r |>.dvd_of_dvd_mul_left
      ((dvd_mul_right _ j).trans hd)
  obtain ⟨q,hq⟩ := hw
  rw [mul_comm] at hq
  have hq0 : 0 < q := Nat.pos_of_mul_pos_right (show 0 < q * p^r by rw [←hq]; exact hh)
  refine ⟨p,q,j,hp,ho,hq0,hq,?_,hj,hjp⟩
  rw [signs_iff hq0]
  constructor
  · rw [hq,mul_comm q, mul_left_comm] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r) hd
  · intro he
    apply ((signs_iff hh).mp (hs hj)).2
    rw [hq]
    exact he.trans (dvd_mul_right _ _)

end
end LocalArity

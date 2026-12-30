import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def total (w t : I → ℤ) := ∑ i, w i*t i

theorem leastPositive [Nonempty I] {w : I → ℤ} (hw : ∀ i, 0 < w i) :
    ∃ (m : ℤ) (c : I → ℤ), 0 < m ∧ total w c = m ∧
      ∀ x, 0 < total w x → m ≤ total w x := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ x, total w x = n
  have hn : ∃ n, P n := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hi := hw i
    refine ⟨(w i).toNat,by omega,fun j => if i=j then 1 else 0,?_⟩
    simp [total,mul_ite,hi.le]
  obtain ⟨h0,c,hc⟩ := Nat.find_spec hn
  refine ⟨Nat.find hn,c,by exact_mod_cast h0,hc,?_⟩
  intro x h
  have hu : P (total w x).toNat := ⟨by omega,x,by omega⟩
  have hv := Nat.find_min' hn hu
  omega

theorem commonFactor [Nonempty I] {w : I → ℤ} (hw : ∀ i, 0 < w i) :
    ∃ (m : ℤ) (c v : I → ℤ), 0 < m ∧ (∀ i, 0 < v i) ∧
      (∀ i, w i = m * v i) ∧ total v c = 1 := by
  classical
  obtain ⟨m,c,hm,hc,h⟩ := leastPositive hw
  have hd (i : I) : m ∣ w i := by
    let z (j : I) := (if i = j then 1 else 0) - c j*(w i/m)
    have e : total w z = w i % m := by
      unfold total z
      simp only [mul_sub, mul_ite, mul_one, mul_zero,←mul_assoc,sum_sub_distrib,
        Fintype.sum_ite_eq, ←sum_mul]
      rw [show ∑ j, w j*c j = m from hc,Int.emod_def]
    have h0 := Int.emod_nonneg (w i) hm.ne'
    have h1 := Int.emod_lt_of_pos (w i) hm
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    have hx := h z (by omega)
    omega
  choose v hv using hd
  refine ⟨m,c,v,hm,fun i => pos_of_mul_pos_right
    ((hw i).trans_eq (hv i)) hm.le,hv,?_⟩
  apply mul_left_cancel₀ hm.ne'
  rw [mul_one]
  apply Eq.trans _ hc
  unfold total
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by rw [hv, mul_assoc])

end
end IntegerAssembly

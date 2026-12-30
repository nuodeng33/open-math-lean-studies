import ChordOrder

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ}

def digit (m : ℕ) {d : ℕ} (i : Fin (d+1)) : ℤ[X] :=
    C ((m : ℤ)^(d-i.val)) * X^i.val

theorem low_coeff (m : ℕ) (i : Fin (d+1)) (T : ℤ[X]) :
    (digit m i*T).coeff i.val = (m : ℤ)^(d-i.val)*T.coeff 0 := by
  rw [digit,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]

theorem other_coeff (m : ℕ) {i j : Fin (d+1)} (hne : j ≠ i) (T : ℤ[X]) :
    (m : ℤ)^(d+1-i.val) ∣ (digit m j*T).coeff i.val := by
  rw [digit,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h]
    have hn : j.val ≠ i.val := fun e => hne (Fin.ext e)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · rw [ite_eq_right h,mul_zero]
    exact dvd_zero _

def encode (m : ℕ) {d : ℕ} (T : Fin (d+1) → ℤ[X]) :=
    ∑ i, digit m i * T i

theorem expose (hm : 0 < m) {T : Fin (d+1) → ℤ[X]} (ht : hidden m d (encode m T))
    (i : Fin (d+1)) : (m : ℤ) ∣ (T i).coeff 0 := by
  have e := ht i.val (by omega)
  rw [encode,Polynomial.finsetSum_coeff,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),low_coeff] at e
  have hh : (m : ℤ)^(d+1-i.val) ∣
      ∑ j ∈ Finset.univ.erase i, (digit m j * T j).coeff i.val :=
    Finset.dvd_sum fun j hj => other_coeff m (Finset.mem_erase.mp hj).1 _
  have hg := (dvd_add_left hh).mp e
  have hn : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show d+1-i.val=d-i.val+1 by omega,pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ hn)] at hg
  exact hg

end
end CycleRead

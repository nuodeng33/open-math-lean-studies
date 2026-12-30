import KSFinalHdColumns

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

open Matrix

def column (h : ℕ → R) (f : Fin (d+1) → ℕ) (a : ℕ) (i : Fin (d+1)) :=
  h (f i + a)

theorem replace_col (h : ℕ → R) (f g : Fin (d+1) → ℕ)
    (j : Fin (d+1)) (a : ℕ) :
    ((minor h f g).updateCol j (column h f a)).det =
      (minor h f (Function.update g j a)).det := by
  congr 1
  ext i l
  by_cases e : l = j <;> simp [e, minor, column]

theorem shift_column (h : ℕ → R) (f : Fin (d+1) → ℕ)
    (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1)
    (a : ℕ) :
    (fun i => read h q (f i + a)) =
      (∑ j : Fin d, q j.castSucc • column h f (a+j.val)) + column h f (a+d) := by
  ext i
  rw [read, Fin.sum_univ_castSucc]
  simp [column, hq, Finset.sum_apply, Nat.add_assoc]

theorem lower_step (h : ℕ → R) (hc : Controls h d)
    (f g : Fin (d+1) → ℕ) (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1)
    (he : ∀ i, read h q d ∣ read h q i)
    (j : Fin (d+1)) (a : ℕ) (hj : g j = a + d)
    (hl : ∀ k : Fin d,
      leading h d * read h q d ∣ (minor h f (Function.update g j (a+k.val))).det) :
    leading h d * read h q d ∣ (minor h f g).det := by
  let A := minor h f g
  have hv := inserted_dvd h hc f g j (fun i => read h q (f i+a)) _
    (fun i => he (f i+a))
  rw [shift_column h f q hq, det_updateCol_add, replace_col h f g j (a+d),
    ← hj, Function.update_eq_self] at hv
  have hs : leading h d * read h q d ∣
      (A.updateCol j (∑ i : Fin d, q i.castSucc • column h f (a+i.val))).det := by
    rw [← cramer_apply, map_sum, Finset.sum_apply]
    apply Finset.dvd_sum
    intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, cramer_apply]
    exact dvd_mul_of_dvd_right (by show _ ∣ ((minor h f g).updateCol j _).det
                                   rw [replace_col]; exact hl i) _
  exact (dvd_add_right hs).mp hv

theorem sum_update_lt (g : Fin (d+1) → ℕ) (j : Fin (d+1)) {a : ℕ}
    (ha : a < g j) :
    (∑ i, Function.update g j a i) < ∑ i, g i := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = j
    · subst i
      simpa using ha.le
    · simp [h]
  · exact ⟨j, Finset.mem_univ _, by simpa using ha⟩

end OneDet
end KSFinal

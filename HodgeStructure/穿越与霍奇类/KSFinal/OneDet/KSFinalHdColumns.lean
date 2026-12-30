import KSFinalHdPivot

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

open Matrix

theorem inserted_dvd (h : ℕ → R) (hc : Controls h d)
    (f g : Fin (d+1) → ℕ) (j : Fin (d+1)) (v : Fin (d+1) → R)
    (c : R) (hv : ∀ i, c ∣ v i) :
    leading h d * c ∣ ((minor h f g).updateCol j v).det := by
  rw [det_succ_column _ j]
  apply Finset.dvd_sum
  intro i _
  have e : ((minor h f g).updateCol j v).submatrix i.succAbove j.succAbove =
      minor h (f ∘ i.succAbove) (g ∘ j.succAbove) := by
    ext a b
    simp [minor, submatrix_apply]
  rw [e, updateCol_self, mul_comm]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (hv i) _) (hc _ _)

theorem minor_dvd (h : ℕ → R) (hc : Controls h d)
    (f g : Fin (d+1) → ℕ) : leading h d ∣ (minor h f g).det := by
  have hv := inserted_dvd h hc f g (Fin.last d)
    (fun i => minor h f g i (Fin.last d)) 1 (fun _ => one_dvd _)
  simpa using hv

theorem all_short (h : ℕ → R)
    (f g : Fin (d+1) → ℕ) (hs : ∀ j, g j < d) : (minor h f g).det = 0 := by
  let e : Fin (d+1) → Fin d := fun j => ⟨g j, hs j⟩
  have hn : ¬Function.Injective e := by
    intro hi
    have hcard := Fintype.card_le_of_injective e hi
    simp at hcard
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
  apply det_zero_of_column_eq hij
  intro a
  simp [minor, show g i = g j from congrArg Fin.val he]

end OneDet
end KSFinal

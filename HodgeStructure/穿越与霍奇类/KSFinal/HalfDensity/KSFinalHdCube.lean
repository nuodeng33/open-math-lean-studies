import KSFinalHdConjugate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

namespace KSFinal
namespace HalfDensity

open Finset

open Module

abbrev Cube (E : Type*) (n : ℕ) := (Fin n → Bool) → E

variable (E : Type*) [AddCommGroup E] [Module ℚ E]

def separate (n : ℕ) : Cube E (n+1) ≃ₗ[ℚ] (Cube E n × Cube E n) where
  toFun x := (fun w => x (Fin.cons false w), fun w => x (Fin.cons true w))
  invFun p w := if w 0 then p.2 (Fin.tail w) else p.1 (Fin.tail w)
  left_inv x := by
    funext w
    have c := Fin.cons_self_tail w
    cases h : w 0 <;> rw [h] at c <;> simp [c,h]
  right_inv x := by
    apply Prod.ext <;> funext w <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def raise : (n : ℕ) → Module.End ℚ (Cube E n)
  | 0 => 0
  | n+1 => (separate E n).symm.toLinearMap.comp
    ((step (raise n)).comp (separate E n).toLinearMap)

theorem raise_iff (n : ℕ) (x : Cube E (n+1)) :
    separate E n (raise E (n+1) x) = step (raise E n) (separate E n x) := by
  rw [raise,LinearMap.comp_apply]
  exact (separate E n).apply_symm_apply _

theorem cube_profile [FiniteDimensional ℚ E] (n : ℕ) :
    Profile (raise E n) n (finrank ℚ E) := by
  induction n with
  | zero =>
    rw [raise]
    have f : finrank ℚ (Cube E 0) = finrank ℚ E := by
      unfold Cube
      rw [Module.finrank_pi_fintype]
      simp
    rw [← f]
    exact stage_zero _
  | succ n ih => exact move _ _ _ (raise_iff E n) (extend ih)

theorem cube_kernel [FiniteDimensional ℚ E] (n : ℕ) :
    finrank ℚ (LinearMap.ker (raise E n)) = n.choose (n/2) * finrank ℚ E :=
  central (cube_profile E n)

end HalfDensity
end KSFinal

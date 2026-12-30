import TideMass
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

def wm (p : ℚ) : Vec n →ₗ[ℚ] Vec n where
  toFun x := weight p x
  map_add' x y := by
    funext j
    simp only [weight,wave,shift,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  map_smul' u x := by
    funext j
    simp only [weight,wave,shift,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
      RingHom.id_apply]
    ring

omit [NeZero n] in
theorem wm_act (p : ℚ) (x : Vec n) : wm p x = weight p x := rfl

omit [NeZero n] in
theorem lap_act (p : ℚ) (x : Vec n) : lap (wm p x) = wm p (lap x) := by
  funext j
  simp only [wm_act,weight,lap,wave,shift,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  rw [add_right_comm j 1 2,add_right_comm j 1 (-2),add_right_comm j (-1) 2,add_right_comm j (-1) (-2)]
  ring

theorem size_zero {x : Vec n} (h : size x ≤ 0) : x = 0 := by
  funext j
  exact abs_nonpos_iff.mp ((single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans h)

theorem wm_bij {p : ℚ} (hp : 3 ≤ p) : Function.Bijective (wm (n:=n) p) := by
  have hi : Function.Injective (wm (n:=n) p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := weight_bound hp x
    rw [←wm_act,hx,show size (0:Vec n) = 0 by simp [size],mul_zero] at h
    have hp2 : 0 < 3*p^2 := by nlinarith
    exact size_zero (nonpos_of_mul_nonpos_right h hp2)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end
end ShortLevel

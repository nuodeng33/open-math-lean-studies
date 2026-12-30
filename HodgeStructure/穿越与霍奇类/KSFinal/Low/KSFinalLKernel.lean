import KSFinalLDerivative
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev Real8 := Fin 8 → ℝ

theorem lin_norm (x y z : Real8) (a b c : ℝ) :
    vDot ℝ d (a • x+b • y+c • z) (a • x+b • y+c • z) =
      a^2*vDot ℝ d x x + b^2*vDot ℝ d y y + c^2*vDot ℝ d z z +
      2*a*b*vDot ℝ d x y + 2*a*c*vDot ℝ d x z + 2*b*c*vDot ℝ d y z := by
  have eq (u v w : Real8) : vDot ℝ d (u+v) w = vDot ℝ d u w + vDot ℝ d v w := by
    simp only [vDot,Pi.add_apply,mul_add,add_mul]
    ring
  have comm (u v : Real8) : vDot ℝ d u v=vDot ℝ d v u := by
    unfold vDot
    ring
  have eq' (u v w : Real8) : vDot ℝ d u (v+w) = vDot ℝ d u v + vDot ℝ d u w := by
    rw [comm,eq,comm v,comm w]
  simp only [eq,eq',Readings.vDot_scaled]
  rw [comm y x,comm z x,comm z y]
  ring

theorem nonpos_zero (hd : 0<d) (z : Real8) (h1 : z 1=0) (h2 : z 2=0)
    (h : 0≤vDot ℝ d z z) : z=0 := by
  have hm : 0 < (d:ℝ) := Rat.cast_pos.mpr hd
  have hn : 0 ≤ (d:ℝ)*z 0*z 0 := by rw [mul_assoc]; exact mul_nonneg hm.le (mul_self_nonneg _)
  simp only [vDot,h1,h2,zero_mul,add_zero,neg_mul] at h
  have hh : (d:ℝ)*z 0*z 0 = 0 := by
    nlinarith [sq_nonneg (z 3),sq_nonneg (z 4),sq_nonneg (z 5),sq_nonneg (z 6),sq_nonneg (z 7)]
  rw [mul_assoc] at hh
  have hz : z 0=0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hm.ne')
  have all (i : Fin 8) : z i=0 := by
    fin_cases i
    · exact hz
    · exact h1
    · exact h2
    · change z 3=0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (z 4),sq_nonneg (z 5),sq_nonneg (z 6),sq_nonneg (z 7)]
    · change z 4=0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (z 3),sq_nonneg (z 5),sq_nonneg (z 6),sq_nonneg (z 7)]
    · change z 5=0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (z 3),sq_nonneg (z 4),sq_nonneg (z 6),sq_nonneg (z 7)]
    · change z 6=0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (z 3),sq_nonneg (z 4),sq_nonneg (z 5),sq_nonneg (z 7)]
    · change z 7=0
      apply mul_self_eq_zero.mp
      nlinarith [sq_nonneg (z 3),sq_nonneg (z 4),sq_nonneg (z 5),sq_nonneg (z 6),sq_nonneg (z 7)]
  exact funext all

theorem null_no (hd : 0<d) (x y z : Real8)
    (hx : vDot ℝ d x x=1) (hy : vDot ℝ d y y=1) (he : vDot ℝ d x y=0)
    (hxz : vDot ℝ d x z=0) (hyz : vDot ℝ d y z=0) (hz : vDot ℝ d z z=0) :
    z=0 := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] Real8 :=
    { toFun := fun v => v 0 • x+v 1 • y+v 2 • z
      map_add' := by
        intro v w
        simp only [Pi.add_apply,add_smul]
        abel
      map_smul' := by
        intro a v
        simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply] }
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    ((LinearMap.proj 1).comp T).prod ((LinearMap.proj 2).comp T)
  have hn : ¬Function.Injective g := by
    intro h
    have hi := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_self,Fintype.card_fin] at hi
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨h0,hne⟩ := not_imp.mp hv
  have h₁ : T v 1 = 0 := congrArg Prod.fst h0
  have h₂ : T v 2 = 0 := congrArg Prod.snd h0
  have heq : vDot ℝ d (T v) (T v) = v 0^2+v 1^2 := by
    rw [show T v = v 0 • x+v 1 • y+v 2 • z from rfl,lin_norm,hx,hy,he,hxz,hyz,hz]
    ring
  have hf := nonpos_zero hd _ h₁ h₂ (by rw [heq];positivity)
  have nz : vDot ℝ d (T v) (T v)=0 := by rw [hf];simp [vDot]
  rw [heq] at nz
  have h3 : v 0=0 := by nlinarith [sq_nonneg (v 1)]
  have h4 : v 1=0 := by nlinarith [sq_nonneg (v 0)]
  have h5 : v 2≠0 := by
    intro hw
    apply hne
    funext i
    fin_cases i
    exact h3
    exact h4
    exact hw
  change v 0 • x+v 1 • y+v 2 • z=0 at hf
  rw [h3,h4,zero_smul,zero_smul,zero_add,zero_add] at hf
  exact (smul_eq_zero.mp hf).resolve_left h5

end Low
end
end KSFinal

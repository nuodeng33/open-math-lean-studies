module
public import StructureCompetition.Physical45.FiveStrict
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45 Transition45 Filter Topology
noncomputable section

def gapOrd (d : Ordered) : ℝ := d.2.2.2.2-d.2.2.2.1
def lowOrd (d : Ordered) (i : ℕ) : ℝ :=
 d.2.2.2.2 * arm d.1 d.2.1 d.2.2.2.1 i - d.2.2.2.1*arm d.1 d.2.2.1 d.2.2.2.2 i
def highOrd (d : Ordered) (i : ℕ) : ℝ :=
 arm d.1 d.2.2.1 d.2.2.2.2 i-arm d.1 d.2.1 d.2.2.2.1 i - d.1 8*lowOrd d i
theorem cleared_factors (d : Ordered) (hd : ascending d) (i : ℕ) :
 lowOrd d i=gapOrd d*lo (forget d) i ∧ highOrd d i=gapOrd d*hi (forget d) i := by
 obtain ⟨h1,h2⟩ := selected_positions hd
 have co := ordered_forget hd
 have ip := congrArg (fun d : Ordered => d.2.1) co
 have iq := congrArg (fun d : Ordered => d.2.2.1) co
 change interpolate (forget d) (minus (forget d)) = d.2.1 at ip
 change interpolate (forget d) (plus (forget d)) = d.2.2.1 at iq
 rw [h1] at ip
 rw [h2] at iq
 have hd0 := (forget_positive hd).le
 have hp := arm_row ((position_roots hd0).mpr (Or.inr h1.symm)) i
 have hq := arm_row ((position_roots hd0).mpr (Or.inl h2.symm)) i
 rw [ip] at hp
 rw [iq] at hq
 have proj : (forget d).1=d.1 := rfl
 rw [proj] at hp hq
 dsimp [lowOrd,highOrd,gapOrd]
 rw [hp,hq]
 constructor <;> ring

def clearedRows (w : Cubic) (d : Ordered) : Active := fun a =>
 let i := address (slot a)
 convolution (highOrd d) (lowOrd d) i + gapOrd d^2*(d.1 9*rowT d.1 i+d.1 10*rowH d.1 i-nil w a)
theorem clearedRows_eq (w : Cubic) (d : Ordered) (hd : ascending d) :
 clearedRows w d = gapOrd d^2 • (model 0 (forget d)-nil w) := by
 funext a
 let i := address (slot a)
 have mulconv : convolution (highOrd d) (lowOrd d) i=gapOrd d^2*convolution (hi (forget d)) (lo (forget d)) i := by
  unfold convolution
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold trim
  rw [(cleared_factors d hd t).2,(cleared_factors d hd (i-t)).1]
  split <;> split <;> ring
 change convolution _ _ i + _ = gapOrd d^2*(model 0 (forget d) a-nil w a)
 rw [packed_model,target_eq,mulconv]
 change _=gapOrd d^2*(convolution (hi (forget d)) (lo (forget d)) i+
   (d.1 9*rowT d.1 i+d.1 10*rowH d.1 i)-nil w a)
 ring
/-- At a genuine zero the product rule contributes no derivative of the clearing factor.
This is the derivative in all 39 ordered variables, not a fixed-shape Jacobian. -/
theorem cleared_derivative {w : Cubic} {d : Ordered} (hd : ascending d)
 (hc : model 0 (forget d)=nil w) :
 fderiv ℝ (clearedRows w) d=gapOrd d^2 • fderiv ℝ (model 0 ∘ Marks45.forget) d := by
 let f := model 0 ∘ Marks45.forget
 have mf : DifferentiableAt ℝ f d := ((fixed_table model model_smooth 0).differentiable (by simp)).differentiableAt.comp d
    ((forget_smooth hd).differentiableAt (by simp))
 have m : DifferentiableAt ℝ (fun d : Ordered => gapOrd d ^ 2) d := by unfold gapOrd;fun_prop
 have close : clearedRows w =ᶠ[𝓝 d] (fun e => gapOrd e^2 • (f e-nil w)) :=
  (ascending_open.eventually_mem hd).mono (fun e he => clearedRows_eq w e he)
 have h := (m.hasFDerivAt.smul (mf.hasFDerivAt.sub_const (nil w))).congr_of_eventuallyEq close
 have he : f d - nil w=0 := sub_eq_zero.mpr hc
 simpa only [he,ContinuousLinearMap.smulRight_zero,add_zero] using h.fderiv

theorem cleared_injective_iff {w : Cubic} {d : Ordered} (hd : ascending d)
 (hc : model 0 (forget d)=nil w) :
 Function.Injective (fderiv ℝ (clearedRows w) d) ↔ Function.Injective (fderiv ℝ (model 0 ∘ Marks45.forget) d) := by
 rw [cleared_derivative hd hc]
 have hn : gapOrd d ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hd.ne')
 constructor
 · intro h x y he
   apply h
   simp [he]
 · intro h x y he
   apply h
   exact (smul_right_injective _ hn) he

#print axioms clearedRows_eq
#print axioms cleared_derivative
#print axioms cleared_injective_iff
end
end StructureCompetition.Physical45.Radial

module

public import StructureCompetition.BinaryForms.Commutator

/-! Successive perpendicular derivatives of the angular derivative, before and after all support sites are used. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {S T : Finset ℝ} {a : ℝ → ℝ} {q : ℝ}

def kernelFactor (T : Finset ℝ) := traceForm T.card (vanishAt T)

theorem kernel_value (T : Finset ℝ) (x : ℝ) :
    kernelFactor T x=∏ t∈T, sin (x-t) := vanish_value _ _

theorem kernel_insert (h : q∉T) (x : ℝ) :
    kernelFactor (insert q T) x=sin (x-q)*kernelFactor T x := by
  rw [kernel_value,kernel_value,Finset.prod_insert h]

theorem kernel_derivative (h : q∉T) (x : ℝ) :
    deriv (kernelFactor (insert q T)) x =
      cos (x-q)*kernelFactor T x + sin (x-q)*deriv (kernelFactor T) x := by
  have hs : HasDerivAt (fun z => sin (z-q)) (cos (x-q)) x := by
    simpa using ((hasDerivAt_id' x).sub_const q).sin
  have hd : DifferentiableAt ℝ (kernelFactor T) x :=
    (trace_derivative (vanish_form _) _).differentiableAt
  rw [show kernelFactor (insert q T)=(fun z => sin (z-q))*kernelFactor T from
    funext (kernel_insert h)]
  exact (hs.mul hd.hasDerivAt).deriv

theorem kernel_at (h : q∈T) :
    deriv (kernelFactor T) q=∏ t∈T.erase q, sin (q-t) := by
  conv_lhs => rw [←Finset.insert_erase h]
  rw [kernel_derivative (Finset.notMem_erase _ _),sub_self,cos_zero,sin_zero,one_mul,
    zero_mul,add_zero,kernel_value]

def stage (d : ℕ) (S T : Finset ℝ) (a : ℝ → ℝ) (c : ℝ) :=
  blend d S (fun t => -c*a t*deriv (kernelFactor T) t) (fun t => c*a t*kernelFactor T t)

theorem stage_form (d : ℕ) (S T : Finset ℝ) (a : ℝ → ℝ) (c : ℝ) :
    Form d (stage d S T a c) := blend_form _ _ _ _

theorem stage_start (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) :
    stage d S ∅ a 1=rotor d (mixture d S a) := by
  have he : kernelFactor ∅=fun _ => 1 := funext fun t => by simp [kernel_value]
  simp [stage,blend,he,mixture]

theorem stage_step (h : q∉T) (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) (c : ℝ) :
    sweep (d+1) q (traceForm (d+1) (stage (d+1) S T a c)) =
      traceForm d (stage d S (insert q T) a ((↑(d+1):ℝ)*c)) := by
  rw [stage,sweep_blend,stage]
  congr 2
  · funext t
    rw [incline,incline,kernel_derivative h,show t-(q+π/2)=t-q-π/2 by ring,sin_sub_pi_div_two]
    ring
  funext t
  rw [incline,kernel_insert h]
  ring

theorem stage_finish (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) (c : ℝ) :
    stage d S S a c=mixture d S (fun t => -c*a t*deriv (kernelFactor S) t) := by
  have he : mixture d S (fun t => c*a t*kernelFactor S t)=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hv : kernelFactor S t=0 := vanish_zero ht
    simp [hv]
  rw [stage,blend,he]
  simp [rotor,edge]

end
end StructureCompetition.BinaryForms

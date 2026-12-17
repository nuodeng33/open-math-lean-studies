module

public import MAISO6Fit
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! The positive readout block is a right inverse chart for the full
network derivative, not a derivative within the one-parameter family. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6SquareProbes MAIS.O6Noncancelling Real Filter Topology
variable {p k : ℕ}

theorem output_smooth {J : Type} [Fintype J] :
    ContDiff ℝ ⊤ (output : Params J p → Output p) := by
  unfold output contribution hidden
  fun_prop

def tangent (k : ℕ) (V : Output p) : Params (Slots p k) p
  | .inl (i,j) => (0,0,V i j)
  | .inr _ => 0

variable [NeZero p]
theorem shift_output (k : ℕ) (D V : Output p) (t s : ℝ) :
    output (family k D t + s • tangent k V) =
    output (family k D t) + s • positiveReadout η V := by
  funext a b c
  have hbase (i j : Fin p) : contribution (family k D t + s • tangent k V) (.inl (i,j)) a b c =
      contribution (family k D t) (.inl (i,j)) a b c + s*(V i j c * probe η 1 i j a b) := by
    have hh : hidden (family k D t + s • tangent k V) (.inl (i,j)) a b = probe η 1 i j a b := by
      rw [← base_hidden k D t]
      simp [hidden,tangent]
    rw [contribution,contribution,hh,base_hidden]
    simp [tangent]
    ring
  have hextra (l : Fin k) : contribution (family k D t + s • tangent k V) (.inr l) a b c =
      contribution (family k D t) (.inr l) a b c := by simp [contribution,hidden,tangent]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,output,Fintype.sum_sum_type,
    Fintype.sum_prod_type,hbase,hextra,Finset.sum_add_distrib,positiveReadout,← Finset.mul_sum]
  ring

theorem full_rank (k : ℕ) (D : Output p) (t : ℝ) :
    Function.Surjective (fderiv ℝ output (family k D t)) := by
  intro Y
  obtain ⟨V,hV⟩ := positiveReadout_surjective η_pos.ne' Y
  let w := family k D t
  let d := tangent k V
  refine ⟨d,?_⟩
  have H : HasDerivAt (fun s : ℝ => w + s • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add w)
  have HH := ((output_smooth.differentiable (by simp)) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) H (by simp)
  have e : output ∘ (fun s : ℝ => w+s • d) = (fun s : ℝ => output w+s • Y) := by
    funext s
    rw [Function.comp_apply,shift_output,hV]
  rw [e] at HH
  exact HH.unique (by simpa using (((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add (output w)))

#print axioms output_smooth
#print axioms full_rank
end
end MAIS.O6

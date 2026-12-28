module

public import StructureCompetition.BinaryForms.QuadraticRates

/-! Represent every shifted or reflected trace by a form, preserving both norms and all differences. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q U V : ℝ[X]} {a b e : ℝ}

def Motion (d : ℕ) (a b e : ℝ) (P Q : ℝ[X]) :=
  ∀ x, traceForm d Q x=a*traceForm d P (e*x+b)

theorem inverse_angle (he : |e|=1) (x b : ℝ) : e*(e*(x-b))+b=x := by
  linarith only [congrArg (fun z => z*(x-b)) (signed_square he)]

theorem motion_mixture (d : ℕ) (a b : ℝ) (he : |e|=1) (S : Finset ℝ) (w : ℝ → ℝ) :
    Motion d a b e (mixture d S w) (∑ s∈S, (a*w s) • axis d (e*(s-b))) := by
  intro x
  rw [trace_sum,mixture_value,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have h : e*(x-e*(s-b))=e*x+b-s := by
    linarith only [inverse_angle he s b]
  rw [trace_scale,axis_value,←signed_cos _ he,h,mul_assoc]

theorem Form.move (hp : Form d P) (a b : ℝ) (he : |e|=1) :
    ∃ Q, Form d Q ∧ Motion d a b e P Q := by
  obtain ⟨S,w,rfl⟩ := hp.as_mixture
  exact ⟨_,natDegree_sum_le_of_forall_le _ _ (fun s _ => (axis_form _ _).scale _),
    motion_mixture d a b he S w⟩

theorem Motion.pairing (h : Motion d a b e P Q) (g : Motion d a b e U V)
    (ha : |a|=1) (he : |e|=1) (hp : Form d P) (hq : Form d Q) :
    pair d Q V=pair d P U := by
  obtain ⟨S,w,rfl⟩ := hp.as_mixture
  have ht := motion_mixture d a b he S w
  have hh : Q=∑ s∈S, (a*w s) • axis d (e*(s-b)) := trace_ext hq
    (natDegree_sum_le_of_forall_le _ _ (fun _ _ => (axis_form _ _).scale _))
    (fun x _ => (h x).trans (ht x).symm)
  rw [hh,pair_sum,mixture_pair]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pair_scale,axis_pair,g _ ,inverse_angle he,mul_mul_mul_comm,←sq,signed_square ha,one_mul]

theorem Motion.sub (h : Motion d a b e P Q) (g : Motion d a b e U V) :
    Motion d a b e (P-U) (Q-V) := by
  intro x
  rw [trace_sub,trace_sub,h x,g x,mul_sub]

theorem Motion.bombieri_eq (h : Motion d a b e P Q) (ha : |a|=1) (he : |e|=1)
    (hp : Form d P) (hq : Form d Q) : bombieri d Q=bombieri d P :=
  congrArg Real.sqrt (h.pairing h ha he hp hq)

theorem Motion.spectral_eq (h : Motion d a b e P Q) (ha : |a|=1) (he : |e|=1) :
    spectral d Q=spectral d P := by
  apply le_antisymm
  · refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
    rw [h x,abs_mul,ha,one_mul]
    exact trace_le _ _ _
  refine (spectral_le_iff _ _ _).mpr (fun x => ?_)
  have h₁ := trace_le d Q (e*(x-b))
  rwa [h _,inverse_angle he,abs_mul,ha,one_mul] at h₁

end
end StructureCompetition.BinaryForms

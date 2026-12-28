module

public import StructureCompetition.BinaryForms.OneSided

/-! Positive signed contact decompositions, allowing contacts outside the support. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {s : ℝ}

def axis (d : ℕ) (s : ℝ) := atom d (cos s) (sin s)

theorem axis_form (d : ℕ) (s : ℝ) : Form d (axis d s) := atom_form _ _ _

theorem axis_pair (d : ℕ) (s : ℝ) (Q : ℝ[X]) : pair d (axis d s) Q=traceForm d Q s := by
  rw [pair_comm,axis,pair_atom,traceForm]

theorem axis_value (d : ℕ) (s t : ℝ) : traceForm d (axis d s) t=cos (t-s)^d := by
  rw [axis,traceForm,hom_atom,cos_sub,mul_comm (cos t),mul_comm (sin t)]

def mixture (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) := ∑ s ∈ S, a s • axis d s

theorem mixture_form (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) : Form d (mixture d S a) :=
  natDegree_sum_le_of_forall_le _ _ (fun s _ => (axis_form d s).scale _)

theorem mixture_pair (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) (Q : ℝ[X]) :
    pair d (mixture d S a) Q=∑ s ∈ S, a s * traceForm d Q s := by
  rw [mixture,pair_sum]
  simp only [pair_scale,axis_pair]

theorem mixture_value (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) (t : ℝ) :
    traceForm d (mixture d S a) t=∑ s ∈ S, a s * cos (t-s)^d := by
  rw [mixture,trace_sum]
  simp only [trace_scale,axis_value]

structure Support (d : ℕ) (P : ℝ[X]) (S : Finset ℝ) (w : ℝ → ℝ) : Prop where
  unit : spectral d P=1
  active : ∀ s∈S, s∈contacts d P
  pos : ∀ s∈S, 0<w s
  repr : P = mixture d S (fun s => w s * traceForm d P s)

def Balanced (d : ℕ) (P : ℝ[X]) := ∃ S w, Support d P S w

namespace Support

theorem form (h : Support d P S w) : Form d P := h.repr.symm ▸ mixture_form _ _ _

theorem nonzero (h : Support d P S w) : P≠0 := spectral_unit_ne h.unit

theorem nonempty (h : Support d P S w) : S.Nonempty := by
  by_contra! e
  apply h.nonzero
  exact h.repr.trans (by simp [mixture,e])

theorem location (h : Support d P S w) (s) (hs : s∈S) : s∈period := (h.active s hs).1

theorem sign (h : Support d P S w) (s) (hs : s∈S) : Active d P s := (h.active s hs).2

theorem pairing (h : Support d P S w) (Q : ℝ[X]) :
    pair d P Q=∑ s ∈ S, w s * traceForm d P s * traceForm d Q s := by
  conv_lhs => lhs; rw [h.repr]
  exact mixture_pair _ _ _ _

theorem mass (h : Support d P S w) : energy d P=∑ s ∈ S, w s := by
  rw [energy,h.pairing]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_assoc,←sq,(h.sign s hs).square,mul_one]

theorem size (h : Support d P S w) (hn : Nonconstant d P) : S.card≤d := by
  obtain ⟨hf,hd⟩ := contact_count h.form h.unit.le hn
  rw [←Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun s hs => h.active s hs : (S : Set ℝ) ⊆ contacts d P) hf).trans hd

end Support

end
end StructureCompetition.BinaryForms

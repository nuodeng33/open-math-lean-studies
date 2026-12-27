module

public import StructureCompetition.Physical45.AllVolumes

/-! A direct bound on every raw scalar of an ordinary seven-product program. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

abbrev Bank (n : ℕ) := Fin n → ℝ[X]

def line {n : ℕ} (S : Bank n) (w : Fin n → ℝ) : ℝ[X] :=
  ∑ i, C (w i) * S i

def Read (B : ℝ) {n : ℕ} (S : Bank n) (p : ℝ[X]) :=
  ∃ w : Fin n → ℝ, ‖w‖ ≤ B ∧ line S w = p

inductive Built (B : ℝ) : (n : ℕ) → Bank n → Prop
  | start : Built B 2 ![1,X]
  | append {n : ℕ} {S : Bank n} {p q : ℝ[X]} :
      Built B n S → Read B S p → Read B S q → Built B (n+1) (Fin.cons (p*q) S)

def Seven (B : ℝ) (p f g : ℝ[X]) :=
  ∃ S : Bank 8, Built B 8 S ∧ Read B S f ∧ Read B S g ∧
    Read B (Fin.cons (f*g) S) p

variable {n : ℕ} {S : Bank n} {a b : ℝ} {p f g : ℝ[X]}

lemma Read.mono (h : Read a S p) (le : a ≤ b) : Read b S p := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨w,hw.trans le,e⟩

lemma Built.mono (h : Built a n S) (le : a ≤ b) : Built b n S := by
  induction h with
  | start => exact .start
  | append _ hp hq ih => exact .append ih (hp.mono le) (hq.mono le)

lemma Seven.mono (h : Seven a p f g) (le : a ≤ b) : Seven b p f g := by
  obtain ⟨T,ht,hf,hg,hp⟩ := h
  exact ⟨T,ht.mono le,hf.mono le,hg.mono le,hp.mono le⟩

lemma Read.entry_bound (h : Read a S p) :
    ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ a) ∧ line S w = p := by
  obtain ⟨w,hw,hp⟩ := h
  exact ⟨w,fun i => by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans hw,hp⟩

end
end StructureCompetition.Physical45.Weights

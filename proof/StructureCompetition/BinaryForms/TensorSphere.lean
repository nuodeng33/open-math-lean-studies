module

public import StructureCompetition.BinaryForms.TensorNearest

/-! Transfer the complete classification to all real symmetric binary arrays on the Frobenius unit sphere. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ArrayTensor d}

def WorstLocal (A : ArrayTensor d) :=
  Symmetric d A ∧ frobSq A=1 ∧ ∃ r : ℝ, 0<r ∧ ∀ B, Symmetric d B → frobSq B=1 →
    frobSq (B-A)<r → errorTensor B≤errorTensor A

def WorstGlobal (A : ArrayTensor d) :=
  Symmetric d A ∧ frobSq A=1 ∧ ∀ B, Symmetric d B → frobSq B=1 → errorTensor B≤errorTensor A

def WorstStrict (A : ArrayTensor d) :=
  Symmetric d A ∧ frobSq A=1 ∧ ∃ r : ℝ, 0<r ∧ ∀ B, Symmetric d B → frobSq B=1 →
    B≠A → frobSq (B-A)<r → errorTensor B<errorTensor A

theorem local_tensor_iff (hp : Form d P) :
    WorstLocal (tensor d P) ↔ LocallyWorst d P := by
  constructor
  · rintro ⟨_,hu,r,hr,h⟩
    rw [tensor_frob] at hu
    refine ⟨hp,hu,r,hr,fun Q _ hv hd => ?_⟩
    rw [←tensor_error,←tensor_error d P]
    exact h _ (tensor_symmetric d Q) ((tensor_frob _ _).trans hv)
      ((tensor_distance _ _ _).trans_lt hd)
  rintro ⟨_,hu,r,hr,h⟩
  refine ⟨tensor_symmetric _ _,(tensor_frob _ _).trans hu,r,hr,fun B hb hv hd => ?_⟩
  rw [←hb.represented,tensor_frob] at hv
  rw [←hb.represented,tensor_distance] at hd
  rw [←hb.represented,tensor_error,tensor_error]
  exact h _ (toForm_degree _) hv hd

theorem global_tensor_iff (hp : Form d P) :
    WorstGlobal (tensor d P) ↔ GloballyWorst d P := by
  constructor
  · rintro ⟨_,hu,h⟩
    rw [tensor_frob] at hu
    refine ⟨hp,hu,fun Q _ hv => ?_⟩
    rw [←tensor_error,←tensor_error d P]
    exact h _ (tensor_symmetric d Q) ((tensor_frob _ _).trans hv)
  rintro ⟨_,hu,h⟩
  refine ⟨tensor_symmetric _ _,(tensor_frob _ _).trans hu,fun B hb hv => ?_⟩
  rw [←hb.represented,tensor_frob] at hv
  rw [←hb.represented,tensor_error,tensor_error]
  exact h _ (toForm_degree _) hv

theorem StrictlyWorst.tensor (h : StrictlyWorst d P) : WorstStrict (tensor d P) := by
  obtain ⟨_,hu,r,hr,h⟩ := h
  refine ⟨tensor_symmetric _ _,(tensor_frob _ _).trans hu,r,hr,fun B hb hv he hd => ?_⟩
  rw [←hb.represented,tensor_frob] at hv
  rw [←hb.represented,tensor_distance] at hd
  rw [←hb.represented,tensor_error,tensor_error]
  exact h _ (toForm_degree _) hv (fun e => he (by rw [←hb.represented,e])) hd

theorem Symmetric.classification (h : Symmetric d A) (hu : frobSq A=1) (hd : 3≤d) :
    let P := toForm A
    let Q := (spectral d P)⁻¹ • P
    (WorstLocal A ↔ Harmonic d Q ∨ RadialPoint d Q) ∧ (WorstGlobal A ↔ Harmonic d Q) ∧
      (RadialPoint d Q → WorstStrict A ∧ ¬WorstGlobal A) ∧
      errorTensor A=1-ratio d P^2 := by
  have hp := toForm_degree A
  have he : energy d (toForm A)=1 := by rw [←tensor_frob,h.represented,hu]
  have hn := unit_nonzero hp he
  constructor
  · exact ((show WorstLocal A ↔ LocallyWorst d (toForm A) by
      simpa only [h.represented] using local_tensor_iff hp)).trans (local_targets hd hp he)
  refine ⟨?_,?_,?_⟩
  · exact ((show WorstGlobal A ↔ GloballyWorst d (toForm A) by
      simpa only [h.represented] using global_tensor_iff hp)).trans (global_targets hd hp he)
  · intro hr
    refine ⟨?_,fun hg => (radial_class hd hr).2 ((global_iff hd).mpr ?_)⟩
    · simpa only [h.represented] using ((radial_strict_ratio hd hp hn hr).worst he).tensor
    exact (global_targets hd hp he).mp ((global_tensor_iff hp).mp (by rwa [h.represented]))
  exact (congrArg errorTensor h.represented.symm).trans
    ((tensor_error d (toForm A)).trans (error_unit he))

end
end StructureCompetition.BinaryForms

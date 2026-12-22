module

public import StructureCompetition.BinaryForms.TensorSphere

/-! The two possible locally worst orbits, their exact squared distances and their entire sets of nearest tensors. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {A B : ArrayTensor d}

theorem NearestTensor.distance (h : NearestTensor d A B) :
    frobSq (A-B)=errorTensor A := by
  have he : IsLeast ((fun U => frobSq (A-U)) '' {U | Pure d U}) (frobSq (A-B)) := by
    refine ⟨⟨B,h.1,rfl⟩,?_⟩
    rintro _ ⟨U,hu,rfl⟩
    exact h.2 _ hu
  exact he.csInf_eq.symm

theorem WorstGlobal.nearest (hd : 3≤d) (h : WorstGlobal A) :
    errorTensor A=1-1/2^(d-1) ∧ {B | NearestTensor d A B}.ncard=d ∧
      ∃ a : ℝ, Set.BijOn (tensor d ∘ projection d (toForm A))
        {t ∈ period | ∃ j : ℤ, (j:ℝ)*π=a+d*t} {B | NearestTensor d A B} := by
  obtain ⟨_,hh,_,he⟩ := h.1.classification h.2.1 hd
  have hp := toForm_degree A
  have hn := unit_nonzero hp (by rw [←tensor_frob,h.1.represented,h.2.1])
  refine ⟨he.trans ?_,?_⟩
  · rw [(sharp_ratio hd hp hn).2.mpr (hh.mp h)]
  simpa only [h.1.represented] using harmonic_tensors hd hp hn (hh.mp h)

theorem WorstLocal.nonglobal (hd : 3≤d) (h : WorstLocal A) (hg : ¬WorstGlobal A) :
    WorstStrict A ∧ (∃ n, d=2*n ∧ errorTensor A=1-(Nat.centralBinom n:ℝ)/2^(2*n)) ∧
      Set.BijOn (tensor d ∘ projection d (toForm A)) period {B | NearestTensor d A B} := by
  obtain ⟨hl,hh,hs,he⟩ := h.1.classification h.2.1 hd
  have hr := (hl.mp h).resolve_left (hh.not.mp hg)
  have hp := toForm_degree A
  have hn := unit_nonzero hp (by rw [←tensor_frob,h.1.represented,h.2.1])
  refine ⟨(hs hr).1,?_,?_⟩
  · rw [←ratio_scale _ _ (inv_ne_zero (spectral_pos hp hn).ne')] at he
    obtain ⟨n,rfl,hr⟩ := hr
    refine ⟨n,rfl,?_⟩
    rcases hr with hr|hr
    · rwa [hr,radial_ratio] at he
    rwa [hr,←neg_one_smul ℝ (radial n),ratio_scale _ _ (by norm_num : (-1:ℝ)≠0),
      radial_ratio] at he
  simpa only [h.1.represented] using radial_tensors (by omega : 0<d) hp hn hr

end
end StructureCompetition.BinaryForms

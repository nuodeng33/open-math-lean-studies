module

public import PairBReal.Continuous

/-! PAIR-CHARTS. The complete ordinary B closure test for arbitrary five-product programs. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def passes : Set Ordinary :=
  {v | HeadOK (fromVec 20 v.1) (fromVec 12 v.2) ∧
    criterion (recover (fromVec 20 v.1) (fromVec 12 v.2))}

lemma closed_passes : IsClosed passes := by
  have hg : ContRows (fun v : Ordinary => fromVec 20 v.1) := (cont_read _).comp continuous_fst
  have hd : ContRows (fun v : Ordinary => fromVec 12 v.2) := (cont_read _).comp continuous_snd
  exact (head_closed hg hd).inter (closed_criterion.preimage (cont_recover hg hd))

lemma passes_iff (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ passes ↔ HeadOK G D ∧ criterion (recover G D) := by
  simp only [passes,mem_ofPred,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le]

lemma true_passes : normalized 20 12 Pair ⊆ passes := by
  rintro _ ⟨G,D,hg,hd,h,rfl⟩
  obtain ⟨z,hf,b,k,hk⟩ := normalized_fits h hg hd
  obtain ⟨hh,hr⟩ := hf.unique
  rw [passes_iff hg hd,hr,←criterion_iff]
  exact ⟨hh,hk.mem⟩

/-- The two readouts are from one arbitrary five-product computation.
Both output caps precede closure, including for sequences at infinity. -/
theorem joint_iff (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔
      HeadOK G D ∧ criterion (recover G D) := by
  refine ⟨fun h => (passes_iff hg hd).mp ?_,fun h => (recover_fits hg hd h.1).sufficient h.2⟩
  exact closure_minimal true_passes closed_passes
    (normalized_mem supportsB (by decide) (by decide) hg hd h)

theorem approaches_iff (hg : Head 20 G) (hd : Head 12 D) :
    Approaches 20 12 Pair G D ↔ HeadOK G D ∧ criterion (recover G D) :=
  (closureB hg hd).symm.trans (joint_iff hg hd)

theorem joint_exists (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔ ∃ z, Fits z G D ∧ criterion z := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨hh,hz⟩ := (joint_iff hg hd).mp h
    exact ⟨_,recover_fits hg hd hh,hz⟩
  rintro ⟨z,hf,hz⟩
  exact hf.sufficient hz

theorem circle_test (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔
      HeadOK G D ∧ ∃ u ∈ circle, test (recover G D) u.1 u.2 := by
  rw [joint_iff hg hd,circle_iff]

end
end MultiplicationBudget.PairBReal

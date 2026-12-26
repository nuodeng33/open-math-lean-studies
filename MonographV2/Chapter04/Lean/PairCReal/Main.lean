module

public import PairCReal.Continuous

/-! PAIR-CHARTS. The full C test on the original joint real closure, with two unrestricted degree-twelve inputs. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

def passes : Set Ordinary :=
  {v | HeadOK (fromVec 24 v.1) (fromVec 8 v.2) ∧
    criterion (recover (fromVec 24 v.1) (fromVec 8 v.2))}

lemma closed_passes : IsClosed passes := by
  have hp : ContRows (fun v : Ordinary => fromVec 24 v.1) := (cont_read _).comp continuous_fst
  have hd : ContRows (fun v : Ordinary => fromVec 8 v.2) := (cont_read _).comp continuous_snd
  exact (head_closed hp hd).inter (criterion_closed.preimage (cont_recover hp hd))

lemma passes_iff (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ passes ↔ HeadOK P D ∧ criterion (recover P D) := by
  simp only [passes,mem_ofPred,fromVec_vec hp.degree.le,fromVec_vec hd.degree.le]

lemma true_passes : normalized 24 8 Pair12 ⊆ passes := by
  rintro _ ⟨P,D,hp,hd,h,rfl⟩
  obtain ⟨y,hy,hf⟩ := normalized_fits h hp hd
  obtain ⟨hk,hr⟩ := hf.unique
  rw [passes_iff hp hd,hr,←criterion_iff,regular_dense]
  exact ⟨hk,subset_closure hy⟩

/-- Both readouts belong to the same five-product program. The last inputs
have degree twelve, with no extra bound on the intermediate register. -/
theorem joint_iff (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔
      HeadOK P D ∧ criterion (recover P D) := by
  refine ⟨fun h => (passes_iff hp hd).mp ?_,fun h => (recover_fits hp hd h.1).sufficient h.2⟩
  exact closure_minimal true_passes closed_passes
    (normalized_mem supportsC (by decide) (by decide) hp hd h)

theorem approaches_iff (hp : Head 24 P) (hd : Head 8 D) :
    Approaches 24 8 Pair12 P D ↔ HeadOK P D ∧ criterion (recover P D) :=
  (closureC hp hd).symm.trans (joint_iff hp hd)

theorem joint_exists (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔ ∃ y, Fits y P D ∧ criterion y := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨hh,hy⟩ := (joint_iff hp hd).mp h
    exact ⟨_,recover_fits hp hd hh,hy⟩
  rintro ⟨y,hf,hy⟩
  exact hf.sufficient hy

end
end MultiplicationBudget.PairCReal

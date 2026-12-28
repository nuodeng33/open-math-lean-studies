module

public import PairB.Circle

/-! Compactness gives necessity for an arbitrary sequence of moving gate coefficients. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

lemma closed_test : IsClosed {v : Data × ℝ × ℝ | test v.1 v.2.1 v.2.2} := by
  have hx : Continuous (fun v : Data × ℝ × ℝ => x v.1) := cont_x continuous_fst
  have hy : Continuous (fun v : Data × ℝ × ℝ => hom v.1 v.2.1 v.2.2) :=
    cont_hom continuous_fst continuous_snd.fst continuous_snd.snd
  simp only [test,parallel,ofPred_and,ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
        (((continuous_apply i).comp hx).mul ((continuous_apply j).comp hy))
        (((continuous_apply j).comp hx).mul ((continuous_apply i).comp hy))))

theorem closed_criterion : IsClosed {z | criterion z} := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose v hv h using fun i => (circle_iff (u i)).mp (hu i)
  obtain ⟨w,hw,φ,hφ,hs⟩ := circle_compact.tendsto_subseq hv
  have he : Tendsto (fun i => (u (φ i),v (φ i))) atTop (𝓝 (z,w)) :=
    (ht.comp hφ.tendsto_atTop).prodMk_nhds hs
  exact (circle_iff z).mpr ⟨w,hw,closed_test.mem_of_tendsto he
    (Eventually.of_forall fun i => h (φ i))⟩

theorem necessary {z : Data} (h : z ∈ closure realized) : criterion z := by
  apply closure_minimal _ closed_criterion h
  rintro u ⟨_,b,B,hb⟩
  exact Or.inl ⟨b,hb.1,by rw [hb.2];exact parallel.scale _ _⟩

end
end MultiplicationBudget.PairB

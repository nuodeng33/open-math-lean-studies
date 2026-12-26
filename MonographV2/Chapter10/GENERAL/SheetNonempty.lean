import GoodCellConsumer
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

theorem rawSignClosed_nonempty {m : ℕ} (hm : 1≤m) (b : Bool) :
    (rawSignClosed m b).Nonempty := by
  obtain ⟨z,hz⟩ := fullDegree_witness m
  have hp : rawMap m z ∈ rawSignClosed m true := subset_closure
    ⟨mem_range_self z,by simp [signPositive,hz]⟩
  cases b
  · exact ⟨_,rawSignClosed_reflect hm true _ hp⟩
  · exact ⟨_,hp⟩

theorem rawSignSheet_nonempty {m : ℕ} (hm : 1≤m) (b : Bool) (sg esg : ℕ→Bool) :
    (rawSignSheet m b sg esg).Nonempty := by
  by_contra h
  have he : rawSignSheet m b sg esg = ∅ := not_nonempty_iff_eq_empty.mp h
  have hh := rawSignSheet_closed_image m b sg esg
  rw [he,image_empty,closure_empty] at hh
  exact (rawSignClosed_nonempty hm b).ne_empty hh.symm

theorem ambientSheet_nonempty {m : ℕ} (hm : 1≤m) (b : Bool) (sg esg : ℕ→Bool) :
    (ambientSheet m b sg esg).Nonempty := by
  obtain ⟨w,hw⟩ := rawSignSheet_nonempty hm b sg esg
  exact ⟨_,(rawSignSheet_iff_chart m b sg esg
    ⟨w,rawSignSheet_subset_fullDegree m b sg esg hw⟩).mp hw⟩

theorem patternSheet_pathConnected {m : ℕ} (hm : 1≤m) (p : SignPattern m) :
    IsPathConnected (patternSheet m p) :=
  rawSignSheet_pathConnected m p.1 _ _ (rawSignSheet_nonempty hm p.1 _ _)

end
end MF01.General

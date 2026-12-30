import OnlyOrbitGrid

namespace OnlyOrbit

theorem unit_mem {s : Case} {j : ℕ} (h : 0 < j) (g : j < p s) : j ∈ units s := by
  exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩

theorem unique {s : Case} {i j : ℕ} (hi : i < p s) (hj : 0 < j) (gj : j < p s)
    (obs : ∀ k ∈ units s, row s i j k = row s 1 (p s-1) k) :
    i=1 ∧ j=p s-1 := by
  have c : check s i = true := List.all_eq_true.mp (tables s) i (List.mem_range.mpr hi)
  have h : cert s i j = true := List.all_eq_true.mp c j (unit_mem hj gj)
  unfold cert at h
  rcases Bool.or_eq_true_iff.mp h with r | r
  · simpa using r
  · obtain ⟨k,u,v⟩ := List.any_eq_true.mp r
    simp [obs k u] at v

theorem mark {s : Case} {i j : ℕ} (hi : i < p s) (hj : 0 < j) (gj : j < p s)
    {V : Type*} [Zero V] (out : V) (nz : out ≠ 0)
    (test : ∀ k ∈ units s, row s i j k ≠ row s 1 (p s-1) k → out=0) :
    i=1 ∧ j=p s-1 := by
  refine unique hi hj gj ?_
  intro k h
  by_contra ne
  exact nz (test k h ne)

end OnlyOrbit

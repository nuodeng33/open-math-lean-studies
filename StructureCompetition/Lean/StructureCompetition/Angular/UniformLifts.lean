module

public import StructureCompetition.Angular.StableScales

/-! Relative openness and compactness of the output directions give a uniform upper bound on one lift per direction. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {P F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {d : ℕ} {C : Cone P} {f : P → F} {x : P} {y : F} {t : ℝ}

theorem Homogeneous.covers (h : Homogeneous C d f) (hv : C.vertex∈stableCore f) :
    f '' stableCore f=closure (range f) := by
  refine Set.Subset.antisymm ((image_subset_range _ _).trans subset_closure) ?_
  have hh := stable_open hv (univ_mem : (univ : Set P)∈𝓝 C.vertex)
  rw [h.vertex,univ_inter,Metric.mem_nhdsWithin_iff] at hh
  obtain ⟨ε,hε,hb⟩ := hh
  intro z hz
  let r := ε/(‖z‖+1)
  have hr : 0<r := by unfold r;positivity
  have hh : r*(‖z‖+1)=ε := div_mul_cancel₀ _ (by positivity)
  have he : r • z∈Metric.ball (0:F) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    linarith only [hh,hr]
  have hi := h.output_scale (inv_pos.mpr hr) (hb ⟨he,h.closure_scale hr.le hz⟩)
  rwa [inv_smul_smul₀ hr.ne'] at hi

def shortImage (C : Cone P) (f : P → F) (n : ℕ) :=
  f '' ({x | C.size x<n}∩stableCore f)

omit [NormedSpace ℝ F] in
lemma relative_open {S L : Set F} (hy : S∈𝓝[L] y) :
    y∈interior (S∪Lᶜ) := by
  obtain ⟨U,ho,hyu,hu⟩ := mem_nhdsWithin.mp hy
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds hyu)
  intro z hz
  rcases em (z∈L) with hl|hl
  · exact Or.inl (hu ⟨hz,hl⟩)
  exact Or.inr hl

omit [NormedSpace ℝ F] in
theorem short_lifts [ProperSpace F] (C : Cone P)
    (hs : ∀ y∈closure (range f), y≠0 → y∈f '' stableCore f) :
    ∃ M : ℝ, 0<M ∧ ∀ y∈closure (range f), ‖y‖=1 →
      ∃ x∈stableCore f, f x=y ∧ C.size x<M := by
  let L := closure (range f)
  let U (n : ℕ) := interior (shortImage C f n ∪ Lᶜ)
  have hc := (isCompact_sphere (0:F) 1).inter_right (show IsClosed L from isClosed_closure)
  have he : Metric.sphere (0:F) 1∩L⊆⋃ n, U n := by
    rintro z ⟨hz,hl⟩
    have ne : z≠0 := by
      rw [Metric.mem_sphere,dist_zero_right] at hz
      exact norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    obtain ⟨p,hp,rfl⟩ := hs z hl ne
    obtain ⟨n,hn⟩ := exists_nat_gt (C.size p)
    have hb : {y | C.size y<n}∈𝓝 p :=
      (isOpen_lt C.size_continuous continuous_const).mem_nhds hn
    exact mem_iUnion.mpr ⟨n,relative_open (stable_open hp hb)⟩
  have hm : Monotone U := by
    intro i j hij
    exact interior_mono (union_subset_union_left _ (image_mono
      (inter_subset_inter_left _ (fun x h => lt_of_lt_of_le (show C.size x < i from h) (Nat.cast_le.mpr hij)))))
  obtain ⟨n,hn⟩ := hc.elim_directed_cover U (fun _ => isOpen_interior) he hm.directed_le
  refine ⟨n+1,by positivity,?_⟩
  intro z hz he
  have hv := interior_subset (hn (show z∈Metric.sphere (0:F) 1∩L from
    ⟨by rw [Metric.mem_sphere,dist_zero_right,he],hz⟩))
  obtain ⟨p,⟨hp,hp'⟩,eq⟩ := hv.resolve_right (fun h => h hz)
  exact ⟨p,hp',eq,lt_trans hp (by linarith)⟩

end
end StructureCompetition.Angular

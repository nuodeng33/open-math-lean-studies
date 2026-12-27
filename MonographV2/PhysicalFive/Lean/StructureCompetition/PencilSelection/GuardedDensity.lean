module

public import StructureCompetition.PencilSelection.GuardedMarks

/-!
# The guarded genuine chart has the same closure

PAIR-OBSTRUCTION.md §6. The interpolating path keeps the old
terminal vector in the moving prefix and the output degree
exactly forty-four at every retained point. A sequence tending
to the original parameter suffices for the coefficient limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem marked_guarded_closure : markedImage ⊆ closure guardedImage := by
  rintro _ ⟨p,⟨P,F,G,z,a,u,hs,hm,hz,ha,rfl⟩,rfl⟩
  obtain ⟨f,g,hf,hg,hf₀,hg₀,hpath⟩ := guarded_chart_path hs hm
  obtain ⟨w,hw,hw₀,_,hmem⟩ := line_old hz genuinePrefix.V.zero_mem
  let eps (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' : Tendsto eps atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall (fun n =>
      show 0 < eps n by unfold eps;positivity)⟩
  let p (t : ℝ) := C a*(f t*g t)+w t
  have hp : PathRows p := ((hf.mul hg).scale (along_const a)).add hw
  have h₀ : p 0 = C a*(F*G)+z := by unfold p; rw [hf₀,hg₀,hw₀]
  have h₁ : ∀ᶠ n in atTop, (p (eps n)).natDegree ≤ 44 ∧
      coefficients (taylor u (p (eps n))) ∈ guardedImage := by
    filter_upwards [he'.eventually hpath] with n hn
    obtain ⟨h,hc,ht⟩ := hn
    exact ⟨(h.standard.product_degree ha (bounded_V _ _ (hmem _))).le,
      h.guarded_image hc ht (hmem _) ha u⟩
  rw [← h₀]
  have hd : (p 0).natDegree ≤ 44 := by
    rw [h₀]
    exact (hs.product_degree ha (bounded_V P _ hz)).le
  have hh := (hp.limit he).translate (tendsto_const_nhds (x := u)) hd
    (h₁.mono fun _ hn => hn.1)
  exact mem_closure_of_tendsto hh.pack (h₁.mono fun _ hn => hn.2)

theorem marked_guarded_equal : closure markedImage = closure guardedImage :=
  le_antisymm (closure_minimal marked_guarded_closure isClosed_closure)
    (closure_mono guarded_marked)

theorem ordinary_marked_equal : closure ordinaryImage = closure markedImage :=
  le_antisymm (closure_minimal ordinary_in_marked_closure isClosed_closure)
    (marked_guarded_equal.trans_le (closure_mono guarded_ordinary))

end
end StructureCompetition.PencilSelection

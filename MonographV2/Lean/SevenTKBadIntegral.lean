import SevenTKBadCover
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def sevenSign (i:Fin 2) : ℝ := if i=0 then -1 else 1
theorem sevenSign_abs (i:Fin 2) : |sevenSign i|=1 := by
  unfold sevenSign
  split <;> norm_num
private theorem sevenSign_surj (s:ℝ) (hs:s∈({-1,1}:Set ℝ)) : ∃ i:Fin 2,sevenSign i=s := by
  rcases Set.mem_insert_iff.mp hs with hs|hs
  · exact ⟨0,by simp [sevenSign,hs]⟩
  · have h':s=1:=Set.mem_singleton_iff.mp hs
    exact ⟨1,by simp [sevenSign,h']⟩

theorem sevenTKBad_finCover (R c:ℝ) (hR:0<R) :
    sevenTKBad R c ⊆ ⋃ i:Fin 2,⋃ j:Fin 2,
      sevenTKChart R c (sevenSign i) (sevenSign j) '' sevenTKOuterDomain := by
  intro y hy
  have hc:=sevenTKBad_covered R c hR hy
  obtain ⟨σ,hc⟩:=mem_iUnion.mp hc
  obtain ⟨hσ,hc⟩:=mem_iUnion.mp hc
  obtain ⟨τ,hc⟩:=mem_iUnion.mp hc
  obtain ⟨hτ,hyc⟩:=mem_iUnion.mp hc
  obtain ⟨i,hi⟩:=sevenSign_surj σ hσ
  obtain ⟨j,hj⟩:=sevenSign_surj τ hτ
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩
  rw [hi,hj]
  exact hyc

/-- Physical high-coordinate failure integral is bounded by the four
actual signed chart integrals with the genuine Jacobian. Enlarging
past the original square is conservative for all nonnegative functions. -/
theorem sevenTKBad_lintegral_upper (R c:ℝ) (hR:0<R)
    (f:(Fin 2→ℝ)→ℝ≥0∞) :
    (∫⁻ y in sevenTKBad R c,f y) ≤
      ∑ i:Fin 2,∑ j:Fin 2,∫⁻ x in sevenTKOuterDomain,
        ENNReal.ofReal (2*R^8*(x 0)^2)*f (sevenTKChart R c (sevenSign i) (sevenSign j) x) := by
  let S := fun i j : Fin 2=>sevenTKChart R c (sevenSign i) (sevenSign j) '' sevenTKOuterDomain
  have hpos:∀x∈sevenTKOuterDomain,0<x 0:=fun _ hx=>hx.1
  calc
    _ ≤ ∫⁻ y in ⋃ i:Fin 2,⋃ j:Fin 2,S i j,f y :=
      lintegral_mono_set (sevenTKBad_finCover R c hR)
    _ ≤ ∑' i:Fin 2,∫⁻ y in ⋃ j:Fin 2,S i j,f y := lintegral_iUnion_le _ _
    _ ≤ ∑' i:Fin 2,∑' j:Fin 2,∫⁻ y in S i j,f y := by
      apply tsum_le_tsum
      intro i
      exact lintegral_iUnion_le _ _
    _ = _ := by
      simp_rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact sevenTK_lintegral R c (sevenSign i) (sevenSign j) hR
        (sevenSign_abs i) (sevenSign_abs j) sevenTKOuterDomain_measurable hpos f

#print axioms sevenTKBad_lintegral_upper
end
end ChapterSixVolume

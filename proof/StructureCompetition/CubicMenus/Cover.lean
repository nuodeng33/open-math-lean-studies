module

public import StructureCompetition.CubicMenus.Cuts
public import StructureCompetition.MatrixPolynomial.MaximalCover

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- Unrestricted choice of b in the counting argument makes the
discontinuity at a=0 a separate issue. -/
theorem covers_iff_hits (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    {K : Set (HermitianMat 𝕜 n)}
    (hSK : {Y | schattenNorm t Y = 1} ⊆ K) (hKB : K ⊆ {Y | schattenNorm t Y ≤ 1})
    (T : Finset (Fin (n+1))) :
    K ⊆ ⋃ p ∈ T, cut b p ↔ Hits (outlierCap n b t) T := by
  have hN := outlierCap_le n b t
  constructor
  · intro h i hi
    obtain ⟨Y,hY,h₁,h₂⟩ := realize_cap 𝕜 hn hb ht
      (show i + (outlierCap n b t-i) = outlierCap n b t by omega)
    obtain ⟨p,hp,hpY⟩ := Set.mem_iUnion₂.mp (h (hSK hY))
    change CutFits _ _ _ _ at hpY
    rw [h₁,h₂] at hpY
    exact ⟨p,hp,hpY.1,by have := hpY.2; omega⟩
  · intro h Y hY
    obtain ⟨p,hp,he⟩ := (hits_iff_fits hN T).mp h _ _
      (outliers_on_ball hb ht (Y := Y) (hKB hY))
    exact Set.mem_iUnion₂.mpr ⟨p,hp,he⟩

/-- Theorem 1 for the closed cuts. The same optimum holds for any
intermediate test set, in particular for both tests in the paper. -/
theorem cut_cover_threshold (hn : 0 < n) (hb : 0 < b) (ht : 0 < t)
    {K : Set (HermitianMat 𝕜 n)}
    (hSK : {Y | schattenNorm t Y = 1} ⊆ K) (hKB : K ⊆ {Y | schattenNorm t Y ≤ 1})
    (k : ℕ) :
    (∃ T : Finset (Fin (n+1)), T.Nonempty ∧ T.card ≤ k ∧ K ⊆ ⋃ p ∈ T, cut b p) ↔
      cutCount n (outlierCap n b t) ≤ k := by
  rw [← exists_hits_iff (outlierCap_le n b t)]
  constructor
  · rintro ⟨T,_,hk,hcov⟩
    exact ⟨T,hk,(covers_iff_hits hn hb ht hSK hKB T).mp hcov⟩
  · rintro ⟨T,hk,hT⟩
    obtain ⟨p,hp,_⟩ := hT 0 (Nat.zero_le _)
    exact ⟨T,⟨p,hp⟩,hk,(covers_iff_hits hn hb ht hSK hKB T).mpr hT⟩

/-- The private spectrum has prescribed signs and belongs to no
other *maximal* output. The original component realizing the cut is
exhibited by component_of_cut. -/
theorem private_sphere_cuts (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) (ha : 0 < a) (ht : 0 < t)
    (hsmall : 2*a^3 < (n:ℝ)^(-(1/t))) (p : Fin (n+1)) :
    let u := (n:ℝ)^(-(1/t))
    let Y := HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u)
    schattenNorm t Y = 1 ∧ (∀ q : Fin (n+1), Y ∈ cut (2*a^3) q ↔ p = q) ∧
      ∀ B ∈ (cubicPoly a).maximalClosedOutputs 𝕜 n, Y ∈ B ↔ B = cut (2*a^3) p := by
  intro u Y
  have he (q : Fin (n+1)) : Y ∈ cut (2*a^3) q ↔ p = q :=
    flat_private 𝕜 p q (by positivity) hsmall
  refine ⟨?_,he,?_⟩
  · have hsum : p.val + (n-p.val) = n := by omega
    have h := flat_norm 𝕜 hsum.le (by omega) ht
    simp only [hsum] at h
    exact h
  · rw [cubic_maximal_closed_outputs 𝕜 ha]
    rintro _ ⟨q,rfl⟩
    exact ⟨fun h => by rw [(he q).mp h], fun h => by rw [h]; exact (he p).mpr rfl⟩

theorem cut_closed (ha : 0 < a) (p : Fin (n+1)) :
    IsClosed (cut (𝕜 := 𝕜) (2*a^3) p) := by
  obtain ⟨_,_,he⟩ := component_of_cut (𝕜 := 𝕜) ha p
  exact he ▸ isClosed_closure

theorem cut_nonempty (ha : 0 < a) (p : Fin (n+1)) :
    (cut (𝕜 := 𝕜) (2*a^3) p).Nonempty := by
  obtain ⟨c,_,he⟩ := component_of_cut (𝕜 := 𝕜) ha p
  rw [← he]
  exact ((componentSet_nonempty _ c).image _).closure

theorem cut_union (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ha : 0 < a) :
    ⋃ p : Fin (n+1), cut (𝕜 := 𝕜) (2*a^3) p = Set.univ := by
  rw [← Set.sUnion_range,← cubic_maximal_closed_outputs 𝕜 ha]
  exact (cubicPoly a).sUnion_maximalClosedOutputs 𝕜 n

end StructureCompetition.CubicMenus

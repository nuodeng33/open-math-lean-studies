import ParityB5CommonBox

noncomputable section
namespace MAIS.CoinLine.ParityChart.B5
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {η δ : ℝ} {K : Set Plane}

/-- Across a compact curvature interval one may keep a finite cover,
rather than force the same word length at all parameters. -/
theorem finite_curvature_cover (hη : 0<η) (ht : Transcendental ℚ η) (hb : b 0=unitAxis)
    (hδ : 0<δ) (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J) {E : ℝ} (hE : 1<E)
    (N : ℕ) :
    ∃ (F : Finset J) (n : J → ℕ) (e : J → ℝ),
      J ⊆ ⋃ q ∈ F, Set.Ioo ((q:ℝ)-e q) ((q:ℝ)+e q) ∧
      ∀ q ∈ F, N ≤ n q ∧ 0 < e q ∧ e q < 1 ∧
        ∀ x ∈ K, ((perturbedWords η (q:ℝ) δ b K (n q) (e q,x)).card : ℝ) ≤ E^(n q) := by
  have hh (q : J) := common_box_count (ζ₀:=(q:ℝ)) hη ht hb hδ hK hE N
  choose n hn e he h' hw using hh
  let U (q : J) := Set.Ioo ((q:ℝ)-e q) ((q:ℝ)+e q)
  obtain ⟨F,hF⟩ := hJ.elim_finite_subcover U (fun _ => isOpen_Ioo)
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,sub_lt_self _ (he _) , lt_add_of_pos_right _ (he _)⟩)
  exact ⟨F,n,e,hF,fun q _ => ⟨hn q,he q,h' q,hw q⟩⟩

#print axioms finite_curvature_cover
end MAIS.CoinLine.ParityChart.B5


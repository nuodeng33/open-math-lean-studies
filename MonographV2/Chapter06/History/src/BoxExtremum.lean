import CompetitionEndpoint
/-! QUARTIC-COMPETITION §1 real 51-dimensional base, Euclidean metric, true normalized
32-history closures. This is the actual extremum J, not the comparison with E_8. -/
namespace MF25.ChapterSix.HistoryJets
open Set Metric MF25.ChapterSix.Quartic
noncomputable section
def eL56 (x : Base) : ℝ := ⨆ a : ℝ, infDist (pair x a) (closure rawTilted)
def eH56 (x : Base) : ℝ := infDist x (closure horizontalBases)
def unitBox56 : Set Base := WithLp.toLp 2 '' {x : Fin 51 → ℝ | ∀ i, x i ∈ Icc (-1) 1}
theorem mem_unitBox56 (x : Base) : x ∈ unitBox56 ↔ ∀ i, x i ∈ Icc (-1) 1 := by
  constructor
  · rintro ⟨v,h,rfl⟩; exact h
  · intro h; exact ⟨WithLp.ofLp x,h,rfl⟩
theorem compact_unitBox56 : IsCompact unitBox56 :=
  (isCompact_pi_infinite (fun _ : Fin 51 => isCompact_Icc (α:=ℝ) (a:=-1) (b:=1))).image
    (PiLp.continuous_toLp 2 (fun _:Fin 51=>ℝ))
theorem eL56_bounded (x : Base) :
    BddAbove (range (fun a : ℝ => infDist (pair x a) (closure rawTilted))) := by
  refine ⟨dist x zeroHigh,?_⟩
  rintro _ ⟨a,rfl⟩; rw [← dist_same_height x zeroHigh a]
  exact infDist_le_dist_of_mem (subset_closure (tilted_anchor a))
theorem eL56_lipschitz : LipschitzWith 1 eL56 := by
  apply LipschitzWith.of_le_add
  intro x y
  apply ciSup_le
  intro a
  calc infDist (pair x a) (closure rawTilted)
       ≤ infDist (pair y a) (closure rawTilted) + dist (pair x a) (pair y a) :=
           infDist_le_infDist_add_dist
    _ ≤ eL56 y + dist x y := by
          rw [dist_same_height];exact add_le_add_left (le_ciSup (eL56_bounded y) a) _
theorem eH56_lipschitz : LipschitzWith 1 eH56 := lipschitz_infDist_pt _
theorem actual_J56_attained :
    ∃ x ∈ unitBox56, IsGreatest ((fun z=>min (eH56 z) (eL56 z)) '' unitBox56)
       (⨆ a : ℝ, infDist (pair x a) jointBoundary56) := by
  obtain ⟨x,hx,hm⟩ := compact_unitBox56.exists_isMaxOn
    (show unitBox56.Nonempty from ⟨0,(mem_unitBox56 _).2 (by intro i; change (-1:ℝ)≤0 ∧ (0:ℝ)≤1; norm_num)⟩)
    ((eH56_lipschitz.continuous.min eL56_lipschitz.continuous).continuousOn)
  refine ⟨x,hx,?_⟩
  rw [normalized_degree56_error]
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩; exact hm hy
/-- Sharp common compact-interval reduction once an actual exterior cover of width R is provided.
This analytic lemma does not assert the algebraic LOW-PLANE-56 exterior cover. -/
theorem eL56_attained_of_exterior {S : Set Base} {R:ℝ} (hR : 0≤R)
    (hext : ∀ x ∈ S, ∀ a : ℝ, R < |a| → pair x a ∈ closure rawTilted) :
    ∀ x ∈ S, ∃ a ∈ Icc (-R) R, infDist (pair x a) (closure rawTilted) = eL56 x := by
  intro x hx
  let f := fun a : ℝ=>infDist (pair x a) (closure rawTilted)
  have hc : Continuous f := by
    apply (lipschitz_infDist_pt _).continuous.comp
    exact (WithLp.prod_continuous_toLp 2 Base ℝ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-R) R).Nonempty from ⟨0,by constructor <;> linarith⟩) hc.continuousOn
  refine ⟨a,ha,le_antisymm (le_ciSup (eL56_bounded x) a) (ciSup_le fun b => ?_)⟩
  by_cases hb : b ∈ Icc (-R) R
  · exact hm hb
  · have hout : R < |b| := lt_of_not_ge (fun hh => hb (abs_le.mp hh))
    exact (infDist_le_dist_of_mem (hext x hx b hout)).trans (by simpa using (infDist_nonneg : 0 ≤ f a))
#print axioms eL56_lipschitz
#print axioms eH56_lipschitz
#print axioms actual_J56_attained
#print axioms eL56_attained_of_exterior
end
end MF25.ChapterSix.HistoryJets

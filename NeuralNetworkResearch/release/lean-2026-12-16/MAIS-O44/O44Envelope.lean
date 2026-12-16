import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # O44, issue 64: selection at a one-sided endpoint

The infimum is over ALL parameters X. A common compact set need only
dominate those parameters componentwise; it need not contain all minimizers.
No differentiability or uniqueness of an optimizer path is assumed. -/

open Set Filter Topology

namespace O44

noncomputable section

variable {X : Type*} [TopologicalSpace X] {L R : X → ℝ} {K : Set X}

def value (L R : X → ℝ) (t : ℝ) := sInf (range fun x => L x + t * R x)

/-- A single search domain works for every nonnegative penalty. -/
structure Reduction (L R : X → ℝ) (K : Set X) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  loss : Continuous L
  penalty : Continuous R
  nonneg : ∀ x ∈ K, 0 ≤ R x
  dominates : ∀ x, ∃ y ∈ K, L y ≤ L x ∧ R y ≤ R x

theorem Reduction.attained (H : Reduction L R K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x ∈ K, value L R t = L x + t * R x ∧
      ∀ z, L x + t * R x ≤ L z + t * R z := by
  obtain ⟨x, hx, hm⟩ := H.compact.exists_isMinOn H.nonempty
    (H.loss.continuousOn.add ((continuousOn_const (c := t)).mul H.penalty.continuousOn))
  have all (z : X) : L x + t * R x ≤ L z + t * R z := by
    obtain ⟨y, hy, hL, hR⟩ := H.dominates z
    exact (hm hy).trans (add_le_add hL (mul_le_mul_of_nonneg_left hR ht))
  refine ⟨x, hx, IsLeast.csInf_eq ?_, all⟩
  exact ⟨⟨x, rfl⟩, by rintro _ ⟨z, rfl⟩; exact all z⟩

/-- The secondary minimum on the unrestricted argmin, not merely on K. -/
theorem Reduction.selected (H : Reduction L R K) :
    ∃ u ∈ K, L u = value L R 0 ∧ (∀ x, L u ≤ L x) ∧
      ∀ x, L x = L u → R u ≤ R x := by
  obtain ⟨v, hv, hv0, hm⟩ := H.attained (t := 0) le_rfl
  simp only [zero_mul, add_zero] at hv0 hm
  have hc : IsCompact (K ∩ {x | L x ≤ L v}) :=
    H.compact.inter_right (isClosed_le H.loss continuous_const)
  obtain ⟨u, hu, hr⟩ := hc.exists_isMinOn ⟨v, hv, le_refl (L v)⟩
    (H.penalty.continuousOn)
  have huL : L u = L v := le_antisymm hu.2 (hm u)
  refine ⟨u, hu.1, huL.trans hv0.symm, fun x => huL.le.trans (hm x), ?_⟩
  intro x hx
  obtain ⟨y, hy, hyL, hyR⟩ := H.dominates x
  exact (hr (show y ∈ K ∩ {x | L x ≤ L v} from
    ⟨hy, hyL.trans (hx.trans huL).le⟩)).trans hyR

/-- Uniform separation. If a low-penalty competitor exists in the compact
set, its least possible task loss is strictly above the optimum. -/
private theorem gap (H : Reduction L R K) {u : X}
    (hmin : ∀ x, L u ≤ L x) (hsec : ∀ x, L x = L u → R u ≤ R x)
    {a : ℝ} (ha : a < R u) :
    ∃ r : ℝ, L u < r ∧ ∀ z ∈ K, R z ≤ a → r ≤ L z := by
  by_cases hn : (K ∩ {z | R z ≤ a}).Nonempty
  · have hc : IsCompact (K ∩ {z | R z ≤ a}) :=
      H.compact.inter_right (isClosed_le H.penalty continuous_const)
    obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn hn (H.loss.continuousOn)
    refine ⟨L z, lt_of_le_of_ne (hmin z) ?_, fun x hx ha' => hm ⟨hx, ha'⟩⟩
    exact fun h => ha.not_ge ((hsec z h.symm).trans hz.2)
  · exact ⟨L u + 1, by linarith, fun z hz ha' => (hn ⟨z, hz, ha'⟩).elim⟩

/-- All minimizer choices have the same limiting penalty. -/
theorem Reduction.uniform_selection (H : Reduction L R K) {u : X}
    (hmin : ∀ x, L u ≤ L x) (hsec : ∀ x, L x = L u → R u ≤ R x)
    {a : ℝ} (ha : a < R u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : X, (∀ z, L x + t * R x ≤ L z + t * R z) →
      a < R x ∧ R x ≤ R u := by
  obtain ⟨r, hr, hg⟩ := gap H hmin hsec ha
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), L u + t * R u < r := by
    have hcont : Continuous (fun t : ℝ => L u + t * R u) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (hcont.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr)))
  filter_upwards [self_mem_nhdsWithin, hev] with t ht hlt
  have hpos : 0 < t := ht
  intro x hx
  have hcomp := hx u
  constructor
  · by_contra! hxa
    obtain ⟨y, hy, hyL, hyR⟩ := H.dominates x
    have hy' := hg y hy (hyR.trans hxa)
    have hn := mul_nonneg hpos.le ((H.nonneg y hy).trans hyR)
    linarith
  · exact le_of_mul_le_mul_left (by linarith [hmin x] : t * R x ≤ t * R u) hpos

/-- The right derivative is the *minimum* ordered penalty on the original
unpenalized argmin. The chosen secondary minimizer is an output. -/
theorem Reduction.right_derivative (H : Reduction L R K) :
    ∃ u ∈ K, (∀ x, L u ≤ L x) ∧ (∀ x, L x = L u → R u ≤ R x) ∧
      HasDerivWithinAt (value L R) (R u) (Ici 0) 0 := by
  obtain ⟨u, hu, hv, hmin, hsec⟩ := H.selected
  refine ⟨u, hu, hmin, hsec, HasDerivWithinAt.Ici_of_Ioi ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl (0 : ℝ))]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, H.uniform_selection hmin hsec ha] with t ht hsel
    have hp : 0 < t := ht
    obtain ⟨x, _, he, hm⟩ := H.attained hp.le
    rw [slope_def_field, sub_zero, he, ← hv, lt_div_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left (hsel x hm).1 hp, hmin x]
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    obtain ⟨x, _, he, hm⟩ := H.attained hp.le
    rw [slope_def_field, sub_zero, he, ← hv, div_lt_iff₀ hp]
    linarith [hm u, mul_lt_mul_of_pos_left hb hp]

end
end O44

#print axioms O44.Reduction.attained
#print axioms O44.Reduction.uniform_selection
#print axioms O44.Reduction.right_derivative

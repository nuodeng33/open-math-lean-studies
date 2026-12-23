module

public import StructureCompetition.IsolatedGaps.SlopeChart

/-! The two moving-slope additions still miss a common open neighborhood after affine changes. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set Filter Topology
open scoped Polynomial
noncomputable section

def slopeSet : Set (VectorAt Level.eight.degree) :=
  {x | ∃ u : Normal56, extra56 u ∧ Related (value56 u) (make x)}

def thick : (l : Level) → Set (VectorAt l.degree)
  | .six => ∅
  | .seven => ∅
  | .eight => slopeSet

lemma sample_safe : localData .eight (sample .eight) ∈ safe56 := by
  let x := localData .eight (sample .eight)
  have he : value56 x = header .eight 3 1 := by
    unfold value56 x localData
    rw [sample_make,fixed_canonical (header_rows .eight 3 1),(header_rows .eight 3 1).encode_decode]
  change (∀ t ∈ fourSlopes, ¬FixedHit t (value56 x)) ∧ smallCost x < 1
  constructor
  · intro t _
    rw [he]
    exact no_fixed_center t
  rw [smallCost,he]
  norm_num [header,Level.degree,Level.height,Level.k,coeff_X_pow]

theorem recover_slope {x : VectorAt Level.eight.degree} (ht : (make x).coeff Level.eight.degree ≠ 0)
    (hb : betaRow Level.eight.degree (make x) ≠ 0) (hx : x ∈ slopeSet) : extra56 (localData .eight x) := by
  obtain ⟨u,hu,hr⟩ := hx
  have hh := canonical_head (l := .eight) (leading_degree ht) hb
  have he := canonical_unique (encode_head .eight 1 u) (Or.inr rfl) hh
    (hr.trans (related_canonical ht hb))
  rwa [localData,he,decode_encode]

theorem slope_neighborhood : sample .eight ∉ closure slopeSet := by
  have ht : (make (sample .eight)).coeff Level.eight.degree ≠ 0 := by
    rw [sample_make,(header_rows .eight 3 1).top]
    exact one_ne_zero
  have hb : betaRow Level.eight.degree (make (sample .eight)) ≠ 0 := by
    rw [sample_make,fixed_third (header_rows .eight 3 1)]
    exact one_ne_zero
  have hu := (localData_cont (l := .eight) ht hb).preimage_mem_nhds (safe_open.mem_nhds sample_safe)
  rw [mem_closure_iff_frequently,not_frequently]
  filter_upwards [(coefficient_cont _).continuousAt.eventually_ne ht,
    (beta_cont (by decide : 0 < Level.eight.degree) ht).eventually_ne hb,hu] with x hx he hw
  exact fun h => safe_excludes hw (recover_slope hx he h)

theorem thick_misses (l : Level) : sample l ∉ closure (thick l) := by
  cases l
  · simp [thick]
  · simp [thick]
  exact slope_neighborhood

lemma make_scale {d : ℕ} (x : VectorAt d) (a : ℝ) :
    make (a • x) = C a*make x := by
  simp only [make,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

theorem thick_scale {l : Level} {x : VectorAt l.degree} (hx : x ∈ thick l)
    {a : ℝ} (ha : a ≠ 0) : a • x ∈ thick l := by
  cases l
  · exact (Set.notMem_empty _ hx).elim
  · exact (Set.notMem_empty _ hx).elim
  obtain ⟨u,hu,hr⟩ := hx
  exact ⟨u,hu,by rw [make_scale];exact hr.trans (related_scale ha _)⟩

end

end StructureCompetition.IsolatedGaps

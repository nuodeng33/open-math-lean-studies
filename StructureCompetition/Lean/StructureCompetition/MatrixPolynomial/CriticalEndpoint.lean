module

public import StructureCompetition.MatrixPolynomial.CriticalCover

/-! A coverage decision using only comparisons of endpoints of finitely
many real intervals. The same test handles bounded and unbounded targets. -/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

variable {ι : Type*}

/-- Start at a, and check for an extension past each right endpoint
between a (inclusive) and b (exclusive). A branch may start exactly
where the previous one ends. -/
def endpointCover (F : ι → ClosedInterval) (a b : EReal) (T : Finset ι) : Prop :=
  (∃ k ∈ T, (F k).lo ≤ a ∧ a < (F k).hi) ∧
  ∀ i ∈ T, a ≤ (F i).hi → (F i).hi < b →
    ∃ k ∈ T, (F k).lo ≤ (F i).hi ∧ (F i).hi < (F k).hi

/-- For any cut c before the end, a cover must include an interval
starting no later than c and reaching strictly past it. Choose a real
point before the first larger left endpoint, if any. -/
private theorem extends_cut {F : ι → ClosedInterval} {a b c : EReal} {T : Finset ι}
    (hc : IsIntervalCover F {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b} T)
    (ha : a ≤ c) (hb : c < b) :
    ∃ k ∈ T, (F k).lo ≤ c ∧ c < (F k).hi := by
  classical
  let V := T.filter fun i => c < (F i).lo
  have hex : ∃ m : EReal, c < m ∧ m ≤ b ∧ ∀ i ∈ V, m ≤ (F i).lo := by
    by_cases hv : V.Nonempty
    · obtain ⟨i,hi,hm⟩ := V.exists_min_image (fun j => (F j).lo) hv
      exact ⟨min b (F i).lo,lt_min hb (Finset.mem_filter.mp hi).2,min_le_left _ _,
        fun j hj => (min_le_right _ _).trans (hm j hj)⟩
    · exact ⟨b,hb,le_rfl,fun i hi => (hv ⟨i,hi⟩).elim⟩
  obtain ⟨m,hm,hb',hv⟩ := hex
  obtain ⟨x,hx,hxm⟩ := EReal.lt_iff_exists_real_btwn.mp hm
  obtain ⟨k,hk,hmem⟩ := Set.mem_iUnion₂.mp (hc (show x ∈ _ from
    ⟨ha.trans hx.le,hxm.le.trans hb'⟩))
  refine ⟨k,hk,?_,hx.trans_le hmem.2⟩
  by_contra! h
  exact hxm.not_ge ((hv k (Finset.mem_filter.mpr ⟨hk,h⟩)).trans hmem.1)

/-- No real target quantifier remains on the right side. -/
theorem intervalCover_iff_endpointCover (F : ι → ClosedInterval) {a b : EReal}
    (hab : a < b) (T : Finset ι) :
    IsIntervalCover F {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b} T ↔
      endpointCover F a b T := by
  classical
  constructor
  · intro hc
    exact ⟨extends_cut hc le_rfl hab,fun _ _ h₁ h₂ => extends_cut hc h₁ h₂⟩
  · rintro ⟨⟨i,hi,hlo,hhi⟩,hgo⟩ x ⟨hax,hxb⟩
    let S := T.filter fun k => (F k).lo ≤ (x : EReal)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi,hlo.trans hax⟩
    obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun j => (F j).hi) ⟨i,hiS⟩
    obtain ⟨hkT,hkx⟩ := Finset.mem_filter.mp hk
    refine Set.mem_iUnion₂.mpr ⟨k,hkT,hkx,?_⟩
    by_contra! h
    obtain ⟨j,hj,hl,hu⟩ := hgo k hkT (hhi.le.trans (hmax i hiS)) (h.trans_le hxb)
    exact hu.not_ge (hmax j (Finset.mem_filter.mpr ⟨hj,hl.trans h.le⟩))

/-- Both the optimization variable and the constraints are finite.
No inverse words or matrix targets enter the scalar optimization. -/
noncomputable def endpointCoverCount [Fintype ι] (F : ι → ClosedInterval) (a b : EReal) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset ι, T.card = k ∧ endpointCover F a b T}

theorem minCoverCount_eq_endpointCoverCount [Fintype ι] (F : ι → ClosedInterval)
    {a b : EReal} (hab : a < b) :
    minCoverCount F {x : ℝ | a ≤ (x : EReal) ∧ (x : EReal) ≤ b} = endpointCoverCount F a b := by
  unfold minCoverCount endpointCoverCount
  simp only [intervalCover_iff_endpointCover F hab]

theorem tauBall_endpointCoverCount (P : OddPosLeadPoly) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) :
    tauBall P R δ hδ = endpointCoverCount (enlargedRanges P δ hδ) (↑(-R)) (↑R) := by
  have h : ((-R : ℝ) : EReal) < (R : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [← minCoverCount_eq_endpointCoverCount _ h]
  simp only [EReal.coe_le_coe_iff]
  rfl

theorem univ_endpointCoverCount (P : OddPosLeadPoly) {δ : ℝ} (hδ : 0 ≤ δ) :
    minCoverCount (enlargedRanges P δ hδ) Set.univ =
      endpointCoverCount (enlargedRanges P δ hδ) ⊥ ⊤ := by
  rw [← minCoverCount_eq_endpointCoverCount _ bot_lt_top]
  simp

end StructureCompetition.MatrixPolynomial

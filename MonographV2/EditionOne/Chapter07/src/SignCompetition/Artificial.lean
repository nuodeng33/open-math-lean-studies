module

public import SignCompetition.Selection
public import SignCompetition.Zero

/-!
A proper semialgebraic surjection with connected fibers preserves every
zero-product program but separates the two gapwise optima into distinct
robust components. All components below use the same full trace at gap zero.
The uniform minimax value is unchanged by `uniform_branch`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology SignBudget StructureCompetition RealProjection SemiGeometry
namespace SignCompetition.Zero

local instance : NeZero (Pencil.width 0) := ⟨by decide⟩

/-- A continuous change of presentation with a flat interval at slope 4/3.
The first parameter is the intercept. -/
def artificial (p : ℝ × ℝ) : Params 0 :=
  pair p.1 (4/3 + deadzoneMap p.2)

private theorem pair_coords (z : Params 0) : pair (z 0) (z 1) = z := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

private def shift (p : ℝ × ℝ) : Params 0 := pair p.1 (4/3 + p.2)

private theorem continuous_shift : Continuous shift := by
  apply continuous_pi
  intro i
  change Fin 2 at i
  fin_cases i
  · exact continuous_fst
  · exact continuous_const.add continuous_snd

theorem continuous_artificial : Continuous artificial :=
  continuous_shift.comp (continuous_fst.prodMk (continuous_deadzoneMap.comp continuous_snd))

theorem surjective_artificial : Function.Surjective artificial := by
  intro z
  obtain ⟨t, ht⟩ := surjective_deadzoneMap (z 1 - 4/3)
  refine ⟨(z 0, t), ?_⟩
  change pair (z 0) (4/3 + deadzoneMap t) = z
  rw [ht, add_sub_cancel, pair_coords]

/-- The change of presentation is semialgebraic, including its two seams. -/
theorem artificial_presents : Presents id artificial := by
  apply presents_of_graph continuous_artificial surjective_artificial IsEmbedding.id
  let V := Params 0 × (ℝ × ℝ)
  have hb : IsPoly (fun z : V => z.2.1) := (PMap.fst.comp PMap.snd).scalar
  have ht : IsPoly (fun z : V => z.2.2) := (PMap.snd.comp PMap.snd).scalar
  have h₀ : IsPoly (fun z : V => z.1 0) := ((PMap.proj 0).comp PMap.fst).scalar
  have ha : IsPoly (fun z : V => z.1 1 - 4/3) :=
    (((PMap.proj 1).comp PMap.fst).scalar).sub (.const _)
  have hd : Semi (fun z : V => z.1 1 - 4/3 = deadzoneMap z.2.2) := by
    have hi := (IsPoly.const 1).le ht
    have hlo := ht.le (.const (-1))
    refine ((hi.and (ha.eq (ht.sub (.const 1)))).or
      (hi.neg.and ((hlo.and (ha.eq (ht.add (.const 1)))).or (hlo.neg.and ha.zero)))).congr ?_
    intro z
    unfold deadzoneMap
    split_ifs <;> tauto
  refine ((hb.eq h₀).and hd).congr ?_
  rintro ⟨w, p⟩
  change (p.1 = w 0 ∧ w 1 - 4/3 = deadzoneMap p.2) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨p, Prod.ext ?_ rfl⟩
    change pair p.1 (4/3 + deadzoneMap p.2) = w
    rw [h₁, ← h₂, add_sub_cancel, pair_coords]
  · rintro ⟨u, hu⟩
    obtain ⟨rfl, rfl⟩ := (show artificial u = w ∧ u = p from Prod.mk.inj hu)
    exact ⟨rfl, show (4:ℝ)/3 + deadzoneMap u.2 - 4/3 = _ from add_sub_cancel_left _ _⟩

theorem artificial_connected_fibers (w : Params 0) :
    IsConnected (artificial ⁻¹' {w}) := by
  have he : artificial ⁻¹' {w} = {w 0} ×ˢ (deadzoneMap ⁻¹' {w 1 - 4/3}) := by
    ext p
    change artificial p = w ↔ p.1 = w 0 ∧ deadzoneMap p.2 = w 1 - 4/3
    constructor
    · rintro rfl
      exact ⟨rfl, (add_sub_cancel_left ((4:ℝ)/3) _).symm⟩
    · rintro ⟨hb, ht⟩
      rw [artificial, hb, ht, add_sub_cancel, pair_coords]
  rw [he]
  exact isConnected_singleton.prod (isConnected_deadzoneMap_fiber _)

theorem artificial_proper : IsProperMap artificial := by
  let k : Params 0 → ℝ × ℝ := fun z => (z 0, z 1 - 4/3)
  have h : Function.LeftInverse k shift := by
    intro p
    exact Prod.ext rfl (add_sub_cancel_left _ _)
  have hc : Continuous k :=
    (continuous_apply 0).prodMk ((continuous_apply 1).sub continuous_const)
  exact (h.isClosedEmbedding hc continuous_shift).isProperMap.comp
    (isProperMap_id.prodMap isProperMap_deadzoneMap)

/-- The two retained evaluations at ±1 continuously recover both coordinates. -/
private theorem embed_shift : IsClosedEmbedding (finiteOutput 0 0 ∘ shift) := by
  let x : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let ev : ambient 0 0 → ℝ × ℝ := fun y => y.val x
  let k : ambient 0 0 → ℝ × ℝ :=
    fun y => (((ev y).1 + (ev y).2)/2, ((ev y).1 - (ev y).2)/2 - 4/3)
  have hev : Continuous ev := by unfold ev; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have hi : Function.LeftInverse k (finiteOutput 0 0 ∘ shift) := by
    intro p
    simp only [k, ev, Function.comp_apply, outputs_agree, output, view,
      ContinuousMap.coe_mk, shift, pair_eval, x]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  exact hi.isClosedEmbedding hk ((circuit_cont 0 0).comp continuous_shift)

private def flat : ℝ × ℝ → ℝ × ℝ := Prod.map id deadzoneMap

private theorem flat_open : openLocus flat = Prod.snd ⁻¹' openLocus deadzoneMap := by
  have hs : Function.Surjective flat := by
    rintro ⟨b, a⟩
    obtain ⟨t, ht⟩ := surjective_deadzoneMap a
    exact ⟨(b, t), Prod.ext rfl ht⟩
  have hr : closure (range flat) = univ := by rw [hs.range_eq, closure_univ]
  have hd : closure (range deadzoneMap) = univ := by
    rw [surjective_deadzoneMap.range_eq, closure_univ]
  ext ⟨b, t⟩
  change IsOpenAtInTarget flat (b, t) ↔ IsOpenAtInTarget deadzoneMap t
  constructor
  · intro h U hU
    have hu := h _ (prod_mem_nhds Filter.univ_mem hU)
    rw [hr, nhdsWithin_univ] at hu
    rw [hd, nhdsWithin_univ]
    refine Filter.mem_of_superset (isOpenMap_snd.image_mem_nhds hu) ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.2, hp.2, rfl⟩
  · intro h U hU
    obtain ⟨V, hV, W, hW, hs⟩ := mem_nhds_prod_iff.mp hU
    have hw := h _ hW
    rw [hd, nhdsWithin_univ] at hw
    rw [hr, nhdsWithin_univ]
    refine Filter.mem_of_superset (prod_mem_nhds hV hw) ?_
    rintro ⟨b', a⟩ ⟨hb', t', ht', rfl⟩
    exact ⟨(b', t'), hs ⟨hb', ht'⟩, rfl⟩

/-- Neither endpoint of the flat interval is a robust point. -/
theorem artificial_robust :
    robustLocus (finiteOutput 0 0 ∘ artificial) =
      {p : ℝ × ℝ | p.2 < -1} ∪ {p : ℝ × ℝ | 1 < p.2} := by
  change robustLocus ((finiteOutput 0 0 ∘ shift) ∘ flat) = _
  rw [robust_comp_embedding embed_shift, robustLocus, flat_open, deadzoneMap_loci.1]
  exact ((isOpen_lt continuous_snd continuous_const).union
    (isOpen_lt continuous_const continuous_snd)).interior_eq

private theorem side (c : Branch artificial) :
    componentSet (finiteOutput 0 0 ∘ artificial) c ⊆ {p : ℝ × ℝ | p.2 < -1} ∨
    componentSet (finiteOutput 0 0 ∘ artificial) c ⊆ {p : ℝ × ℝ | 1 < p.2} := by
  refine isPreconnected_subset_left_or_right (isConnected_componentSet _ c).isPreconnected
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    ((componentSet_subset_robustLocus _ c).trans artificial_robust.subset) ?_
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨_, h, g⟩
  linarith

/-- In the original graph one robust component contains every weight.
In particular, it contains the continuous optimizer from `continuous_optimal`. -/
theorem raw_single_branch :
    ∃ c : Branch (id : Params 0 → Params 0), branchWeights id c = univ ∧
      ∀ δ : ℝ, value (branchWeights id c) δ = E 0 δ := by
  let k : Params 0 → ℝ × ℝ := fun z => (z 0, z 1 - 4/3)
  have hk : Continuous k :=
    (continuous_apply 0).prodMk ((continuous_apply 1).sub continuous_const)
  have hi : Function.LeftInverse shift k := by
    intro z
    change pair (z 0) (4/3 + (z 1 - 4/3)) = z
    rw [add_sub_cancel, pair_coords]
  have he : IsClosedEmbedding (finiteOutput 0 0) := by
    have h := embed_shift.comp (hi.isClosedEmbedding continuous_shift hk)
    rw [Function.comp_assoc, hi.id, Function.comp_id] at h
    exact h
  have hall : robustLocus (finiteOutput 0 0 ∘ id) = univ := by
    rw [robust_comp_embedding he, robustLocus]
    have hid : openLocus (id : Params 0 → Params 0) = univ := by
      apply eq_univ_of_forall
      intro z U hU
      rw [image_id]
      exact nhdsWithin_le_nhds hU
    rw [hid, interior_univ]
  obtain ⟨c, hc⟩ := connected_subset_robustLocus_subset_component (finiteOutput 0 0 ∘ id)
    isConnected_univ hall.ge
  have hw : branchWeights id c = univ := by
    rw [branchWeights, image_id]
    exact Subset.antisymm (subset_univ _) hc
  exact ⟨c, hw, fun δ => hw.symm ▸ value_univ 0 δ⟩

/-- No single robust component preserves the two pointwise infima.
The unrestricted values are 3/5 and 1/7. On the wrong side the lower
bounds are 2/3 and 1/3, even allowing fresh weights for every gap. -/
theorem artificial_loss (c : Branch artificial) :
    E 0 (1/4) + 1/15 ≤ value (branchWeights artificial c) (1/4) ∨
    E 0 (3/4) + 4/21 ≤ value (branchWeights artificial c) (3/4) := by
  rw [error (by norm_num : (0:ℝ) < 1/4) (by norm_num),
    error (by norm_num : (0:ℝ) < 3/4) (by norm_num)]
  rcases side c with h | h
  · left
    apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have ht : p.2 < -1 := h hp
    have hf : Fits (program 0 (artificial p)) (1/4)
        (dist (goal (1/4)) (output 0 (1/4) (artificial p))) := dist_le_iff.mp le_rfl
    obtain ⟨hu, hv⟩ := hf.2 (1/4) (by norm_num)
    rw [artificial, pair_eval, deadzoneMap_of_le ht.le, abs_le] at hu hv
    rw [artificial, deadzoneMap_of_le ht.le]
    linarith only [ht, hu, hv]
  · right
    apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have ht : 1 < p.2 := h hp
    have hf : Fits (program 0 (artificial p)) (3/4)
        (dist (goal (3/4)) (output 0 (3/4) (artificial p))) := dist_le_iff.mp le_rfl
    obtain ⟨hu, hv⟩ := hf.2 1 (by norm_num)
    rw [artificial, pair_eval, deadzoneMap_of_ge ht.le, abs_le] at hu hv
    rw [artificial, deadzoneMap_of_ge ht.le]
    linarith only [ht, hu, hv]

theorem artificial_no_common_optimum :
    ¬ ∃ c : Branch artificial, value (branchWeights artificial c) (1/4) = E 0 (1/4) ∧
      value (branchWeights artificial c) (3/4) = E 0 (3/4) := by
  rintro ⟨c, hu, hv⟩
  rcases artificial_loss c with h | h <;> linarith

/-- P0 supplies nonempty finite coverage even for this presentation. -/
theorem artificial_cover :
    Finite (Branch artificial) ∧ Nonempty (Branch artificial) ∧
    (⋃ c : Branch artificial, closure (finiteOutput 0 0 '' branchWeights artificial c)) =
      closure (range (finiteOutput 0 0)) := by
  simp only [branchWeights, ← image_comp]
  exact presented_cover (poly_output 0 0) artificial_presents

private theorem endpoint_upper {c : Branch artificial} {p : ℝ × ℝ} {δ ε : ℝ}
    (hd : 0 ≤ δ) (hp : p ∈ closure (componentSet (finiteOutput 0 0 ∘ artificial) c))
    (hf : Fits (program 0 (artificial p)) δ ε) :
    value (branchWeights artificial c) δ ≤ ε := by
  refine (value_of_approximation hd ?_).trans (dist_le_iff.mpr hf)
  rw [branchWeights, ← image_comp]
  exact mem_closure_image ((continuous_output 0 0).comp continuous_artificial).continuousAt hp

private theorem attained {c : Branch artificial} {p : ℝ × ℝ} {δ : ℝ}
    (hp : p ∈ componentSet (finiteOutput 0 0 ∘ artificial) c)
    (hd : δ ∈ Ioo (0:ℝ) 1) (he : artificial p = pair 0 (2/(1+δ))) :
    value (branchWeights artificial c) δ = E 0 δ := by
  refine le_antisymm (value_le (z := artificial p) ⟨p, hp, rfl⟩ ?_) ?_
  · rw [he]
    exact continuous_optimal.2 δ hd
  · apply (Metric.le_infDist ((branch_nonempty artificial c).image _)).mpr
    rintro _ ⟨z, _, rfl⟩
    exact E_le (program_feasible 0 z) (dist_le_iff.mp le_rfl)

/-- Exactly two robust components. Each attains one pointwise optimum.
On the other gap its sharp infimum is approached at an edge of the plateau. -/
theorem artificial_exact :
    ∃ l r : Branch artificial, l ≠ r ∧ (∀ c : Branch artificial, c = l ∨ c = r) ∧
      value (branchWeights artificial l) (1/4) = 2/3 ∧
      value (branchWeights artificial l) (3/4) = 1/7 ∧
      value (branchWeights artificial r) (1/4) = 3/5 ∧
      value (branchWeights artificial r) (3/4) = 1/3 := by
  let f := finiteOutput 0 0 ∘ artificial
  let L := (univ : Set ℝ) ×ˢ Iio (-1 : ℝ)
  let R := (univ : Set ℝ) ×ˢ Ioi (1 : ℝ)
  obtain ⟨l, hl⟩ := connected_subset_robustLocus_subset_component f
    (show IsConnected L from isConnected_univ.prod isConnected_Iio) (by
      rw [show robustLocus f = _ from artificial_robust]
      exact fun _ h => Or.inl h.2)
  obtain ⟨r, hr⟩ := connected_subset_robustLocus_subset_component f
    (show IsConnected R from isConnected_univ.prod isConnected_Ioi) (by
      rw [show robustLocus f = _ from artificial_robust]
      exact fun _ h => Or.inr h.2)
  have h₁ : E 0 (1/4) = 3/5 := by rw [error (by norm_num) (by norm_num)]; norm_num
  have h₃ : E 0 (3/4) = 1/7 := by rw [error (by norm_num) (by norm_num)]; norm_num
  have hL := attained (hl (show (0, -25/21) ∈ L from ⟨mem_univ _, by norm_num⟩))
    (show (3/4:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num) (by
      change pair 0 (4/3 + deadzoneMap (-25/21)) = _
      rw [deadzoneMap_of_le (by norm_num)]
      norm_num)
  have hR := attained (hr (show (0, 19/15) ∈ R from ⟨mem_univ _, by norm_num⟩))
    (show (1/4:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num) (by
      change pair 0 (4/3 + deadzoneMap (19/15)) = _
      rw [deadzoneMap_of_ge (by norm_num)]
      norm_num)
  refine ⟨l, r, ?_, ?_, ?_, hL.trans h₃, hR.trans h₁, ?_⟩
  · intro he
    exact artificial_no_common_optimum ⟨l, he.symm ▸ hR, hL⟩
  · intro c
    obtain ⟨p, hp⟩ := componentSet_nonempty f c
    rcases side c with h | h
    · exact Or.inl (by
        by_contra hn
        exact disjoint_left.mp (componentSet_disjoint_of_ne f hn) hp (hl ⟨mem_univ _, h hp⟩))
    · exact Or.inr (by
        by_contra hn
        exact disjoint_left.mp (componentSet_disjoint_of_ne f hn) hp (hr ⟨mem_univ _, h hp⟩))
  · apply le_antisymm
    · have hb : (0, -1) ∈ closure L := by
        unfold L
        rw [closure_prod_eq, closure_univ, closure_Iio]
        exact ⟨mem_univ _, le_rfl⟩
      apply endpoint_upper (by norm_num) (closure_mono hl hb)
      refine ⟨by norm_num, ?_⟩
      rintro x ⟨hx, hx'⟩
      simp only [artificial, deadzoneMap_of_Icc le_rfl (by norm_num : (-1:ℝ) ≤ 1),
        pair_eval, abs_le]
      constructor <;> constructor <;> linarith
    · rcases artificial_loss l with h | h <;> linarith
  · apply le_antisymm
    · have hb : (0, 1) ∈ closure R := by
        unfold R
        rw [closure_prod_eq, closure_univ, closure_Ioi]
        exact ⟨mem_univ _, le_rfl⟩
      apply endpoint_upper (by norm_num) (closure_mono hr hb)
      refine ⟨by norm_num, ?_⟩
      rintro x ⟨hx, hx'⟩
      simp only [artificial, deadzoneMap_of_ge le_rfl, pair_eval, abs_le]
      constructor <;> constructor <;> linarith
    · rcases artificial_loss r with h | h <;> linarith

end SignCompetition.Zero

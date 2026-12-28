module

public import StructureCompetition.Intrinsic.Layers
public import StructureCompetition.Intrinsic.SlackCost

/-! Every approached base point has a positive lift in the closure with the same component label. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

variable [Finite ι] {T A : Set (E × ℝ)} {x : E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma same_level (c : HeightRule E ι) (k : ℕ) (x : E) :
    ∃ d > (0:ℝ), ∀ᶠ v in 𝓝 x, v ∈ c.testSet k x → (v,d) ∈ layer c k := by
  let := Fintype.ofFinite ι
  obtain ⟨d,hd,h⟩ := Lift.slack_cost c Finset.univ x
  refine ⟨d,hd.1,?_⟩
  filter_upwards [h] with v hv ht
  refine ⟨⟨⟨hd.1.le,hd.2⟩,fun i => ?_⟩,hd.1⟩
  by_cases hr : c.r i x = 0
  · exact (mul_le_of_le_one_left (pow_nonneg (c.nh i v) k) hd.2).trans (ht.2 i hr)
  exact (mul_le_of_le_one_right hd.1.le (pow_le_one₀ (c.nh i v) (c.cap i v))).trans
    (hv i (Finset.mem_univ i) hr).le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem level_contact (hk : 0 < k) (hx : x ∈ c.domain) (reach : Reaches c k S)
    (he : x ∈ closure S) :
    ∃ d, (x,d) ∈ layer c k ∧ (x,d) ∈ closure {z ∈ layer c k | z.1 ∈ S} := by
  obtain ⟨d,_,h⟩ := same_level c k x
  have ht : x ∈ c.testSet k x := ⟨hx,fun i hi => by rw [hx i hi,zero_pow hk.ne',hi]⟩
  refine ⟨d,h.self_of_nhds ht,mem_closure_iff_nhds.mpr fun U hu => ?_⟩
  have ho : ∀ᶠ v in 𝓝 x, (v,d) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hu
  obtain ⟨v,⟨hv,hv'⟩,hm,hv''⟩ := mem_closure_iff_nhds.mp (reach x hx he) _ (ho.and h)
  exact ⟨(v,d),hv,hv' hv'',hm⟩

variable {Z : Type} [TopologicalSpace Z] [TotallyDisconnectedSpace Z] {g : E × ℝ → Z}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Represents.limit (h : Represents c k T) (hk : 0 < k) (hg : ContinuousOn g T)
    (hs : A ⊆ T) (hc : IsPreconnected A) (reach : Reaches c k (Prod.fst '' A))
    {a z : E × ℝ} (ha : a ∈ A) (hz : z ∈ T) (he : z.1 ∈ closure (Prod.fst '' A)) :
    g z = g a := by
  obtain ⟨d,hd,hl⟩ := level_contact hk (h.2 _ hz).1 reach he
  have sub : {y ∈ layer c k | y.1 ∈ Prod.fst '' A} ⊆ T := fun _ hy => h.1 hy.1
  have hm : MapsTo g {y ∈ layer c k | y.1 ∈ Prod.fst '' A} {g a} := by
    rintro y ⟨hy,w,hw,eq⟩
    have eq₁ : g y = g w := by
      have hw' : (y.1,w.2) ∈ T := by rw [← eq];exact hs hw
      have e : g y = g (y.1,w.2) := h.constant hg (h.1 hy) hw'
      rwa [← eq] at e
    exact eq₁.trans ((hc.image g (hg.mono hs)).subsingleton
      (mem_image_of_mem g hw) (mem_image_of_mem g ha))
  have hlim := ((hg _ (h.1 hd)).mono sub).mem_closure hl hm
  exact (h.constant hg hz (h.1 hd)).trans
    ((isPreconnected_singleton.closure.subsingleton hlim (subset_closure (mem_singleton _))))

end Contact

end
end StructureCompetition.Intrinsic

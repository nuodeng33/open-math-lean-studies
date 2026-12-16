import ParityMatch

/-! Obtain one open neighborhood for all tied masks on all pieces of
    both polygons, with simultaneous control of both actual ratios. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Filter
open scoped Topology

def PairOK (k : CutKey) (r : Phase) : Prop :=
  let m := headMask k.2.val
  let z := move m 1 r
  Safe m 1 r ∧ Safe Length827Bridge.full (-1) z ∧ Plane.positive z.2.2.2 ∧
    (move Length827Bridge.full (-1) z).2.2.2 ∈ core (!k.1)

theorem pair_center (k : CutKey) (w : W) (h : w ∈ domain k) :
    ∀ᶠ r in 𝓝 (center w), PairOK k r := by
  let m := headMask k.2.val
  let v := firstMap m w
  have t := polygon_transfer h.1 h.2
  have hm : Tendsto (move m 1) (𝓝 (center w)) (𝓝 (center v)) := by
    rw [show center v = _ from (move_first m w).symm]
    exact (move_cont m 1 w).tendsto
  have hc : Continuous (fun z : Phase => z.2.2.2) := by fun_prop
  have hp : IsOpen {z : W | Plane.positive z} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hv : (center v).2.2.2 ∈ {z : W | Plane.positive z} := t.1
  have h2 : (move Length827Bridge.full (-1) (center v)).2.2.2 ∈ core (!k.1) := by
    rw [move_second]; exact t.2.2.1
  have ht := (move_cont Length827Bridge.full (-1) v).tendsto.comp hm
  exact (safe_center m 1 w).and ((hm.eventually (safe_center Length827Bridge.full (-1) v)).and
    (((hc.continuousAt.tendsto.comp hm).eventually (hp.eventually_mem hv)).and
    ((hc.continuousAt.tendsto.comp ht).eventually ((core_open _).eventually_mem h2))))

def extendsAt (δ : ℝ) (k : CutKey) :=
  ∀ r : Phase, r.2.2.2 ∈ domain k → |r.1| < δ → |r.2.1| < δ →
    |r.2.2.1 - C0| < δ → PairOK k r

theorem neighborhood (k : CutKey) : ∀ᶠ δ in 𝓝 (0:ℝ), extendsAt δ k := by
  have hc : Continuous center := by unfold center;fun_prop
  have hs : center '' domain k ⊆ interior {r | PairOK k r} := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (pair_center k w hw)
  obtain ⟨ρ,hρ,hu⟩ := ((clipped_compact k).image hc).exists_thickening_subset_open
    isOpen_interior hs
  filter_upwards [gt_mem_nhds hρ] with δ hδ
  intro r hr hb hd hl
  have hx : dist r (center r.2.2.2) < ρ := by
    rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]
    simp only [center,Real.dist_eq,sub_zero,dist_self]
    exact max_lt (hb.trans hδ) (max_lt (hd.trans hδ) (max_lt (hl.trans hδ) hρ))
  exact (show r ∈ {r | PairOK k r} from interior_subset (hu (Metric.mem_thickening_iff.mpr ⟨_,⟨_,hr,rfl⟩,hx⟩)))

theorem uniform_pair : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ k, extendsAt δ k := by
  have h : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ k, extendsAt δ k := eventually_all.mpr neighborhood
  have h0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h0.and (((gt_mem_nhds (zero_lt_one : (0:ℝ) < 1) :
    ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1).and h).filter_mono nhdsWithin_le_nhds)).exists

end MAIS.CoinLine.Parity.Original

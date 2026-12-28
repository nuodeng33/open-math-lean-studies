module

public import StructureCompetition.Angular.StrictPieces

/-! The maximal monotone pieces of the lift have precisely the neighboring local extrema as endpoints. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {a b x y : ℝ}

theorem MonotonePiece.sweeps (h : MonotonePiece φ a b) : Sweeps φ a b := by
  refine ⟨h.1,?_⟩
  intro t ht hh
  have he : ∀ᶠ u in 𝓝 t, u∈Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have hm (p : ℝ → Prop) (hp : ∀ᶠ u in 𝓝 t, p u) :
      (∃ u∈Icc a b, u<t ∧ p u) ∧ ∃ u∈Icc a b, t<u ∧ p u := by
    obtain ⟨u,⟨hu,hu'⟩,hl⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (he.and hp)).and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] t, x∈Iio t)).exists
    obtain ⟨v,⟨hv,hv'⟩,hr⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (he.and hp)).and
        (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] t, x∈Ioi t)).exists
    exact ⟨⟨u,Ioo_subset_Icc_self hu,hl,hu'⟩,v,Ioo_subset_Icc_self hv,hr,hv'⟩
  have hv := Ioo_subset_Icc_self ht
  rcases hh with hx|hx
  · obtain ⟨⟨u,hu,hl,hu'⟩,v,hv',hr,hw⟩ := hm _ hx
    exact h.2.elim (fun f => (f hu hv hl).not_ge hu') (fun f => (f hv hv' hr).not_ge hw)
  obtain ⟨⟨u,hu,hl,hu'⟩,v,hv',hr,hw⟩ := hm _ hx
  exact h.2.elim (fun f => (f hv hv' hr).not_ge hw) (fun f => (f hu hv hl).not_ge hu')

def MaximalPiece (φ : ℝ → ℝ) (a b : ℝ) :=
  MonotonePiece φ a b ∧ ∀ x y, x≤a → b≤y → MonotonePiece φ x y → x=a ∧ y=b

theorem MonotonePiece.maximal (h : MonotonePiece φ a b) (ha : IsLocalExtr φ a)
    (hb : IsLocalExtr φ b) : MaximalPiece φ a b := by
  refine ⟨h,fun x y hx hy hv => ⟨le_antisymm hx ?_,le_antisymm ?_ hy⟩⟩
  · exact le_of_not_gt fun hh => hv.sweeps.2 _ ⟨hh,h.1.trans_le hy⟩ ha
  exact le_of_not_gt fun hh => hv.sweeps.2 _ ⟨hx.trans_lt h.1,hh⟩ hb

theorem MapData.piece_maximal (h : MapData d f φ ν) (q : Pieces φ a) :
    MaximalPiece φ q.val.1 q.val.2 := by
  have hs : Sweeps φ q.val.1 q.val.2 := ⟨q.property.2.2.1,
    fun _ ht => (crossing_iff h.continuous).mp (h.piece_crossing q ht)⟩
  exact (hs.monotone h.continuous).maximal q.property.1.2 q.property.2.1.2

theorem MonotonePiece.image (h : MonotonePiece φ a b) (hc : Continuous φ) :
    φ '' Icc a b=Icc (min (φ a) (φ b)) (max (φ a) (φ b)) := by
  have hi := left_mem_Icc.mpr h.1.le
  have hj := right_mem_Icc.mpr h.1.le
  rcases h.2 with hm|hm
  · have he := hm.monotoneOn hi hj h.1.le
    rw [min_eq_left he,max_eq_right he]
    exact Set.Subset.antisymm hm.monotoneOn.mapsTo_Icc.image_subset
      (intermediate_value_Icc h.1.le hc.continuousOn)
  have he := hm.antitoneOn hi hj h.1.le
  rw [min_eq_right he,max_eq_left he]
  exact Set.Subset.antisymm hm.antitoneOn.mapsTo_Icc.image_subset
    (intermediate_value_Icc' h.1.le hc.continuousOn)

end
end StructureCompetition.Angular

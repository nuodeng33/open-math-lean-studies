module

public import StructureCompetition.Angular.Sectors

/-! At the threshold consecutive turns cover the stable set by disjoint open sectors. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {a : ℝ}

def turnSet (φ : ℝ → ℝ) (a : ℝ) := {t∈Icc a (a+2*π) | IsLocalExtr φ t}
abbrev Pieces (φ : ℝ → ℝ) (a : ℝ) := neighboring (turnSet φ a)
def piece (q : Pieces φ a) := sector q.val.1 q.val.2

theorem MapData.turns_finite (h : MapData d f φ ν) (a : ℝ) : (turnSet φ a).Finite :=
  (h.finite_critical a _).subset (fun _ ht => ⟨ht.1,ht.2.deriv_eq_zero⟩)

theorem piece_interval (q : Pieces φ a) :
    Ioo q.val.1 q.val.2⊆Ioo a (a+2*π) :=
  fun _ ht => ⟨q.property.1.1.1.trans_lt ht.1,ht.2.trans_le q.property.2.1.1.2⟩

theorem piece_disjoint (q p : Pieces φ a) (hne : q≠p) : Disjoint (piece q) (piece p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s,hs,r,hr,rfl⟩ ⟨t,ht,w,hw,he⟩
  obtain ⟨ha,hb⟩ := piece_interval q hs
  obtain ⟨hc,hd⟩ := piece_interval p ht
  obtain rfl := rays_meet ha hb hc hd hr hw he
  exact hne (Subtype.ext (neighbors_match q.property p.property hs ht))

theorem MapData.piece_crossing (h : MapData d f φ ν) (q : Pieces φ a)
    (ht : t∈Ioo q.val.1 q.val.2) : Crossing φ t :=
  (crossing_iff h.continuous).mpr fun he =>
    q.property.2.2.2 _ ht ⟨Ioo_subset_Icc_self (piece_interval q ht),he⟩

theorem MapData.piece_inside (h : MapData d f φ ν) (q : Pieces φ a) :
    piece q⊆stableCore f := by
  rintro _ ⟨t,ht,r,hr,rfl⟩
  exact (h.off_vertex (ray_scale_ne hr t)).1.mpr
    (h.lift_open (ray_scale_ne hr t) (positive_directed hr t) (h.piece_crossing q ht))

theorem MapData.turn_endpoints (h : MapData d f φ 0) (ha : φ a=bottom φ) :
    a∈turnSet φ a ∧ a+2*π∈turnSet φ a := by
  have he : φ (a+2*π)=bottom φ := by rw [h.winding,Int.cast_zero,zero_mul,add_zero,ha]
  have hm (t) (ht : φ t=bottom φ) : IsLocalExtr φ t :=
    .inl (Eventually.of_forall (fun s => ht.trans_le (h.bounds s).1))
  exact ⟨⟨⟨le_rfl,by linarith only [pi_pos]⟩,hm a ha⟩,
    ⟨by linarith only [pi_pos],le_rfl⟩,hm _ he⟩

theorem MapData.piece_cover (h : MapData d f φ 0) (he : amplitude φ=2*π)
    (ha : φ a=bottom φ) : stableCore f⊆⋃ q : Pieces φ a, piece q := by
  intro z hz
  have hn : z≠0 := fun eq => h.vertex_criterion.mp (eq ▸ hz) ⟨rfl,he⟩
  let t := toIcoMod two_pi_pos a z.arg
  have hd : directed z t := by rw [directed,show ray t=ray z.arg from ray_wrap _ _,ray_arg]
  have hk := h.open_lift hn hd (stableCore_subset_openLocus _ hz)
  have ht : t∉turnSet φ a := fun hh => (crossing_iff h.continuous).mp hk hh.2
  obtain ⟨hl,hr⟩ := h.turn_endpoints ha
  have hu := toIcoMod_mem_Ico two_pi_pos a z.arg
  have hi : t∈Ioo a (a+2*π) :=
    ⟨lt_of_le_of_ne hu.1 (fun eq => ht (eq ▸ hl)),hu.2⟩
  obtain ⟨q,hq,hq'⟩ := find_neighbors (h.turns_finite a) hl hr hi ht
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,_,hq',_,norm_pos_iff.mpr hn,hd⟩

end
end StructureCompetition.Angular

module

public import RankCompetition.NR01.GaleFlagPartner
public import RankCompetition.NR01.GaleMin

/-!
Minimizing a nonconstant objective drawn from the opposite space selects an incident vertex on each side. The argument uses only complementary subspaces, normalization, and positivity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

theorem restrict_eq (h : Anchor V u b) {q : E}
    (he : ∀ x, x - b ∈ tangent V u → weight q x = 0) :
    q ∈ Perp V := by
  intro x hx
  have hw : x + (1-weight u x) • b - b ∈ tangent V u := by
    rw [h.normalized]
    exact ⟨V.add_mem hx (V.smul_mem _ h.1),
      by simp [h.2.2.2]⟩
  have hk := he _ hw
  rwa [map_add,map_smul,he b (by simp),smul_zero,add_zero] at hk

theorem anchor_charge (h : Anchor V u b) (hu : u ∈ W) (hv : v ∈ W)
    (hf : Perp V ≤ W) (a : ℝ)
    (he : ∀ x, x - b ∈ tangent V u → weight z x = weight v x - a) :
    z ∈ W ∧ ∀ x ∈ V, weight z x = weight v x - a * weight u x := by
  have hh : z - (v - a • u) ∈ Perp V := by
    apply restrict_eq h
    intro x hx
    rw [dot_swap,map_sub,map_sub,map_smul,smul_eq_mul,dot_swap x u,
      ((h.normalized x).mp hx).2,mul_one,dot_swap x v,dot_swap x z,he x hx,sub_self]
  refine ⟨(W.sub_mem_iff_left (W.sub_mem hv (W.smul_mem _ hu))).mp (hf hh),?_⟩
  intro x hx
  have hz : weight (z-(v-a • u)) x = 0 := hh x hx
  rwa [dot_swap,map_sub,map_sub,map_smul,smul_eq_mul,dot_swap x u,dot_swap x v,
    dot_swap x z,sub_eq_zero] at hz

theorem incidence_above (h : Anchor W u c) (hz : z ∈ W) (hz' : ∀ i, 0 ≤ z i)
    (hn : z ≠ 0) (hx : ∀ i, 0 ≤ x i) (he : weight z x = 0) :
    ∃ y : Points (tangent W u) c, Disjoint (support x) (support y.val) := by
  have hp := dot_pos h.2.2.1 hz' hn
  let t := (weight u z)⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have he' : Feasible (tangent W u) c (t • z) := by
    rw [h.feasible]
    exact ⟨W.smul_mem _ hz,fun i => mul_nonneg ht.le (hz' i),
      by rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ hp.ne'⟩
  obtain ⟨y,hy⟩ := vertex_above he'
  refine ⟨y,disjoint_iff.mpr (Subset.trans ?_ hy)⟩
  have hs := disjoint_iff.mp ((weight_zero_iff hz' hx).mp he).symm
  intro i hi
  simp [mem_active.mp (hs hi)]

theorem minimize (h : Anchor V u b) (g : General V) (h' : Anchor W y c)
    (hf : Perp V ≤ W) (hu : u ∈ W) (hv : v ∈ W)
    (hh : ∃ a ∈ V, weight u a ≠ 0 ∧ weight v a = 0)
    (ht : ∃ a ∈ V, weight v a ≠ 0) (hx : Feasible (tangent V u) b x) :
    ∃ p : Points (tangent V u) b, weight v p.val ≤ weight v x ∧
    ∃ q : Points (tangent W y) c, Disjoint (support p.val) (support q.val) := by
  obtain ⟨p,w,hw,hz,hp,he⟩ := choose_minimum (h.generic g) h.no_ray hx v
  obtain ⟨hm,hr⟩ := anchor_charge h hu hv hf _ he
  refine ⟨p,hp,incidence_above h' hm hw ?_ p.property.1.2 hz⟩
  intro hw'
  obtain ⟨a,ha,hu',hv'⟩ := hh
  obtain ⟨d,hd,hd'⟩ := ht
  have hh := hr a ha
  have ht := hr d hd
  rw [hw',dot_swap,map_zero,hv',zero_sub,eq_comm,neg_eq_zero] at hh
  rw [hw',dot_swap,map_zero,(mul_eq_zero.mp hh).resolve_right hu',zero_mul,sub_zero] at ht
  exact hd' ht.symm

end RankCompetition.NR01.Gale.Flag

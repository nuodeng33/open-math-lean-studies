module

public import FixedPointTheorems.brouwer
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
Finite simultaneous prices. Different rows may have different thresholds.
A positive coordinate of the price has a tight row paying at least that price.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RA18.Prices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

def cost (a : κ → ι → ℝ) (p : ι → ℝ) (j : κ) : ℝ := ∑ i, p i * a j i

omit [Fintype κ] [Nonempty κ] in
theorem continuous_cost (a : κ → ι → ℝ) (j : κ) :
    Continuous (fun p => cost a p j) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private def cap (b : κ → ι → ℝ) (i : ι) : ℝ :=
  univ.sup' univ_nonempty fun j => b j i

private def ramp (ε y : ℝ) : ℝ := min 1 (max 0 (1 - y / ε))

private theorem ramp_mem (ε y : ℝ) : ramp ε y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private theorem ramp_of_le {ε y : ℝ} (he : 0 < ε) (hy : y ≤ 0) : ramp ε y = 1 :=
  min_eq_left (le_trans (show (1 : ℝ) ≤ 1 - y / ε by linarith [div_nonpos_of_nonpos_of_nonneg hy he.le])
    (le_max_right ..))

private theorem ramp_of_ge {ε y : ℝ} (he : 0 < ε) (hy : ε ≤ y) : ramp ε y = 0 := by
  have hl : 1 ≤ y / ε := (one_le_div he).mpr hy
  rw [ramp, max_eq_left (sub_nonpos.mpr hl), min_eq_right zero_le_one]

private def offers (a b : κ → ι → ℝ) (h : κ → ℝ) (ε : ℝ) (p : ι → ℝ) (i : ι)
    (j : κ) : ℝ := b j i * ramp ε (cost a p j - h j)

private def step (a b : κ → ι → ℝ) (h : κ → ℝ) (ε : ℝ) (p : ι → ℝ) (i : ι) :=
  univ.sup' univ_nonempty (offers a b h ε p i)

variable (a b : κ → ι → ℝ) (h : κ → ℝ)

private theorem continuous_step (ε : ℝ) : Continuous (step a b h ε) := by
  refine continuous_pi fun i => ?_
  refine Continuous.finset_sup'_apply
    (f := fun j p => offers a b h ε p i j) univ_nonempty fun j _ => ?_
  exact continuous_const.mul (continuous_const.min (continuous_const.max
    (continuous_const.sub (((continuous_cost a j).sub continuous_const).div_const ε))))

private theorem step_mem (hb : ∀ j i, 0 ≤ b j i) (ε : ℝ) (p : ι → ℝ) :
    step a b h ε p ∈ Set.Icc 0 (cap b) := by
  constructor
  · intro i
    obtain ⟨j⟩ : Nonempty κ := inferInstance
    exact le_trans (mul_nonneg (hb j i) (ramp_mem ε (cost a p j - h j)).1)
      (le_sup' (offers a b h ε p i) (mem_univ j))
  · intro i
    refine sup'_le univ_nonempty _ fun j _ => ?_
    exact (mul_le_of_le_one_right (hb j i) (ramp_mem ε (cost a p j - h j)).2).trans
      (le_sup' (fun k => b k i) (mem_univ j))

private def approx (ε : ℝ) : Set (ι → ℝ) :=
  Set.Icc 0 (cap b) ∩ (⋂ j, {p | h j ≤ cost a p j}) ∩
    ⋂ i, ({p | p i = 0} ∪ ⋃ j, {p | p i ≤ b j i} ∩ {p | cost a p j ≤ h j + ε})

private theorem approx_closed (ε : ℝ) : IsClosed (approx a b h ε) := by
  refine (isClosed_Icc.inter (isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_cost a j))).inter (isClosed_iInter fun i => ?_)
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_iUnion_of_finite fun j => (isClosed_le (continuous_apply i) continuous_const).inter
      (isClosed_le (continuous_cost a j) continuous_const))

private theorem approx_iff {ε : ℝ} {p : ι → ℝ} :
    p ∈ approx a b h ε ↔
    (p ∈ Set.Icc 0 (cap b) ∧ ∀ j, h j ≤ cost a p j) ∧
    ∀ i, p i = 0 ∨ ∃ j, p i ≤ b j i ∧ cost a p j ≤ h j + ε := by
  simp only [approx, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_iUnion]

private theorem approx_mono {ε δ : ℝ} (hd : ε ≤ δ) :
    approx a b h ε ⊆ approx a b h δ := by
  intro p hp
  obtain ⟨hl,hr⟩ := (approx_iff a b h).mp hp
  refine (approx_iff a b h).mpr ⟨hl, fun i => ?_⟩
  rcases hr i with hi | ⟨j,hj,hk⟩
  · exact Or.inl hi
  · exact Or.inr ⟨j,hj,hk.trans (add_le_add_right hd _)⟩

private theorem approx_nonempty (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    (hh : ∀ j, h j ≤ ∑ i, b j i * a j i) {ε : ℝ} (he : 0 < ε) :
    (approx a b h ε).Nonempty := by
  let D := Set.Icc (0 : ι → ℝ) (cap b)
  let f : C(D,D) := ⟨fun u => ⟨step a b h ε u, step_mem a b h hb ε u⟩,
    ((continuous_step a b h ε).comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨x,hx⟩ := brouwer_fixed_point D (convex_Icc ..) isCompact_Icc
    ⟨_,step_mem a b h hb ε 0⟩ f
  let p : ι → ℝ := x
  have hf : step a b h ε p = p := congrArg Subtype.val hx
  refine ⟨p,(approx_iff a b h).mpr ⟨⟨x.property,fun j => ?_⟩,fun i => ?_⟩⟩
  · by_contra! hj
    have hpay (i : ι) : b j i ≤ p i := by
      have ht : offers a b h ε p i j ≤ step a b h ε p i :=
        le_sup' (offers a b h ε p i) (mem_univ j)
      rwa [hf,offers,ramp_of_le he (sub_nonpos.mpr hj.le), mul_one] at ht
    exact hj.not_ge ((hh j).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpay i) (ha j i)))
  · obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (offers a b h ε p i)
    change step a b h ε p i = _ at hj
    rw [hf,offers] at hj
    by_cases hc : cost a p j ≤ h j + ε
    · exact Or.inr ⟨j,hj.le.trans (mul_le_of_le_one_right (hb j i) (ramp_mem ..).2),hc⟩
    · left
      rwa [ramp_of_ge he (by linarith : ε ≤ cost a p j - h j), mul_zero] at hj

/-- A finite family of nonnegative rows has simultaneous prices at all feasible
row thresholds. At every positively priced coordinate there is a tight row
whose individual allowance covers its price. -/
theorem simultaneous (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    (hh : ∀ j, h j ≤ ∑ i, b j i * a j i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ j, h j ≤ cost a p j) ∧
      ∀ i, p i = 0 ∨ ∃ j, p i ≤ b j i ∧ cost a p j = h j := by
  classical
  let E := {ε : ℝ // 0 < ε}
  let _ : Nonempty E := ⟨1,one_pos⟩
  let F (ε : E) := approx a b h ε
  have hd : Directed (· ⊇ ·) F := by
    intro ε δ
    exact ⟨⟨min ε.val δ.val,lt_min ε.property δ.property⟩,
      approx_mono a b h (min_le_left ..),approx_mono a b h (min_le_right ..)⟩
  have hc (ε : E) : IsCompact (F ε) :=
    isCompact_Icc.of_isClosed_subset (approx_closed a b h ε) fun _ hp => hp.1.1
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd (fun ε => approx_nonempty a b h ha hb hh ε.property) hc
      (fun ε => approx_closed a b h ε)
  have hp' (ε : E) := (approx_iff a b h).mp (Set.mem_iInter.mp hp ε)
  obtain ⟨⟨hbox,hl⟩,_⟩ := hp' ⟨1,one_pos⟩
  refine ⟨p,hbox.1,hl,fun i => ?_⟩
  by_cases hi : p i = 0
  · exact Or.inl hi
  right
  let s := univ.filter fun j => p i ≤ b j i
  have someRow (ε : E) : ∃ j ∈ s, cost a p j ≤ h j + ε.val := by
    obtain ⟨j,hj,hc'⟩ := ((hp' ε).2 i).resolve_left hi
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,hc'⟩
  obtain ⟨j,hj,-⟩ := someRow ⟨1,one_pos⟩
  obtain ⟨k,hk,hm⟩ := s.exists_min_image (fun j => cost a p j - h j) ⟨j,hj⟩
  refine ⟨k,(mem_filter.mp hk).2,le_antisymm ?_ (hl k)⟩
  by_contra! hlt
  obtain ⟨l,hl',hle⟩ := someRow ⟨(cost a p k - h k) / 2, by linarith⟩
  change cost a p l ≤ h l + (cost a p k - h k) / 2 at hle
  linarith [hm l hl']

end RA18.Prices

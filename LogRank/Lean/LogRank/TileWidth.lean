module

public import LogRank.TileWidthDual
public import LogRank.TileWidthEnergy

/-! A subspace with a uniform charge for lost dimensions has a lower
bound on every independent integral volume, conditional on Capture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Real Module
open scoped Classical

/-- Use the attained normalized minimum, so the dual samples need no
additional factor in their scaling. -/
theorem width_of_sturdy_strong (H : Capture) {X : Type} [Fintype X] [Nonempty X]
    {V : Submodule ℝ (EuclideanSpace ℝ X)} {τ : ℝ}
    (hτ : 0 < τ) (hu : τ ≤ 1) (hV : Mail.Sturdy V τ) :
    width V (Real.sqrt (τ*Fintype.card X/(2:ℝ)^54)) := by
  by_contra ha
  obtain ⟨l,n,b,hl,hl',hn,hw,hi,hv,hb,he⟩ := short_exact V (by positivity) ha
  let P := Submodule.span ℝ (Set.range b)
  let z := sample P
  let v := fun i => l • z i
  let L := Submodule.span ℤ (Set.range v)
  have hW : Weak L := width_sample_weak hl hw b hi hv hb he
  have hm (i : X) : v i ∈ L := Submodule.subset_span (Set.mem_range_self _)
  have hd : finrank ℝ P = n := (finrank_span_eq_card hi).trans (Fintype.card_fin _)
  obtain ⟨hI,hZ,hL⟩ := sample_family hV hτ b hi hv
  have hz (S : Finset X) (hs : S.Nonempty) (h : ∀ i ∈ S, v i = 0) :
      τ*n ≤ log (Fintype.card X:ℝ) - log (S.card:ℝ) := by
    apply hV S hs n b hi hv
    intro i h' j
    have hy : z i = 0 := (smul_eq_zero.mp (h i h')).resolve_left hl.ne'
    have hI' : inner ℝ (z i : EuclideanSpace ℝ X) (b j) = b j i := hI i j
    exact hI'.symm.trans (by rw [hy,Submodule.coe_zero,inner_zero_left])
  have hf (S : Finset X) (hs : S.Nonempty) :
      τ*((n:ℝ) - dim (grid v S) - 1) ≤ log (Fintype.card X:ℝ) - log (S.card:ℝ) := by
    have h := width_scale_dim z hl.ne' S
    rw [grid_dim z] at h
    apply le_trans _ (hL S hs)
    exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub_left (Nat.cast_le.mpr h) _) le_rfl)
      hτ.le
  have hlow := width_energy H v hW hm hτ hu hn hd.le hz hf
  have hsum : ∑ i, ‖v i‖^2 = l^2*(n:ℝ) := by
    simp_rw [v,norm_smul,Real.norm_eq_abs,abs_of_pos hl,mul_pow]
    rw [← Finset.mul_sum]
    exact congrArg (fun t => l^2*t) hZ
  have hsq := pow_le_pow_left₀ hl.le hl'.le 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith only [hlow,hsum,mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) n)]

theorem width_of_sturdy (H : Capture) {X : Type} [Fintype X] [Nonempty X]
    {V : Submodule ℝ (EuclideanSpace ℝ X)} {τ : ℝ}
    (hτ : 0 < τ) (hu : τ ≤ 1) (hV : Mail.Sturdy V τ) :
    width V (Real.sqrt (τ*Fintype.card X/(2:ℝ)^56)) := by
  have h : τ*(Fintype.card X:ℝ)/2^56 ≤ τ*Fintype.card X/2^54 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
  intro t u hi hv hb
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) t).trans
    (width_of_sturdy_strong H hτ hu hV u hi hv hb)

end LogRank.Tile

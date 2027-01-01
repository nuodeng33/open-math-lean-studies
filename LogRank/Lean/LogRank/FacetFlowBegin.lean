module

public import LogRank.FacetFlowPair

/-! Uniform pressure bounds for any surviving label, including the first step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

theorem Job.good (h : Job K s x y z T F) (hi : i ∈ T)
    (hx : test p.W (x i) ≤ 4) (hy : test p.R (y i) ≤ 4) :
    selectOK K (p.act F (z i)) :=
  h.choose _ (board_charge h.hf p.hc p.hd (h.unit i hi))
    (large_op h.real h.lo p.hw p.hr hx hy (h.signed i hi))

theorem Job.fuel (h : Job K s x y z T F) (hi : i ∈ T)
    (hx : test p.W (x i) ≤ 4) (hy : test p.R (y i) ≤ 4) :
    0 < pot K (p.act F (z i)) ∧
    0 ≤ p.fuel K F (z i) ∧ p.fuel K F (z i) ≤ (K:ℝ)^2 := by
  obtain ⟨j,l,M,N,r,hg⟩ := h.good hi hx hy
  unfold Pair.fuel
  exact ⟨hg.pp,by linarith only [hg.lower],by linarith only [hg.upper]⟩

theorem Job.start (h : Job K s x y z T F)
    (hx : ∀ i ∈ T, x i ⬝ᵥ x i ≤ 1) (hy : ∀ i ∈ T, y i ⬝ᵥ y i ≤ 1) :
    Pair.live K F x y z T Pair.initial ∧
    ∀ i ∈ T, (Pair.initial : Pair H L).fuel K F (z i) ≤ (K:ℝ)^2 := by
  have hp : 0 < (K:ℝ) := lt_of_lt_of_le (by norm_num) h.real
  have hi (j : Y) (hj : j ∈ T) : test (Pair.initial (H := H) (L := L)).W (x j) ≤ 1 ∧
      test (Pair.initial (H := H) (L := L)).R (y j) ≤ 1 := by
    simpa only [Pair.initial,test,one_mulVec] using And.intro (hx j hj) (hy j hj)
  have hh (j : Y) (hj : j ∈ T) := (h.fuel hj
    ((hi j hj).1.trans (by norm_num)) ((hi j hj).2.trans (by norm_num))).2
  refine ⟨?_,fun j hj => (hh j hj).2⟩
  intro j hj
  have hdiv := (div_le_one (by positivity : 0 < (K:ℝ)^2)).mpr (hh j hj).2
  exact ⟨(hh j hj).1,by linarith only [(hi j hj).1,hdiv],
    by linarith only [(hi j hj).2,hdiv]⟩

end LogRank.FacetFlow

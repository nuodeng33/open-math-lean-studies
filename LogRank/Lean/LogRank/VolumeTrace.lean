module

public import LogRank.VolumeMinor

/-! A logarithmic real-rank loss suffices for the passage from bounds on all minor moments to the nuclear norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {W L : ℝ}

theorem Moments.trace (hm : Moments M W) (hw : 0 ≤ W) (hr : M.rank ≤ r) :
    nuclear M ≤ 8*W*height r := by
  obtain ⟨U,s,hu,he,hp,hq,hs⟩ := singular M
  let S := univ.filter fun i => s i ≠ 0
  have hh : S.card < 2^height r := (hs.trans hr).trans_lt (lt_two_height r)
  have ha := (hm.weak hw U s hu he hp hs).sum (by positivity) S hh
  have hf : ∑ i ∈ S, s i = ∑ i, s i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra hbad
    exact hn (mem_filter.mpr ⟨hi,hbad⟩)
  rw [hf,← hq] at ha
  exact ha.trans_eq (by ring)

theorem Minors.trace (hm : Minors M L) (hl : 0 ≤ L) (hr : M.rank ≤ r) :
    nuclear M ≤ areaRoot X Y * (8*L*height r) := by
  exact ((hm.moments hl).trace (by unfold areaRoot;positivity) hr).trans_eq (by ring)

end LogRank.Volume

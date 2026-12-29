module

public import LogRank.SpectrumMoment

/-! Small ordered minor moments of a proxy bound the nuclear norm of the reference. The proxy can have arbitrary rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {M N : Matrix X Y ℝ} {W : ℝ}

theorem Budget.trace (hm : Budget M r W) (hw : 0 ≤ W)
    (P : Matrix (Fin m) X ℝ) (ho : P*Pᵀ = 1) (hr : (P*M).rank ≤ r) :
    nuclear (P*M) ≤ 8*W*height r := by
  obtain ⟨U,s,hu,he,hp,hq,hs⟩ := singular (P*M)
  let S := univ.filter fun i => s i ≠ 0
  have hh : S.card < 2^height r := (hs.trans hr).trans_lt (lt_two_height r)
  have ha := (hm.weak hw P ho hr U s hu he hp hs).sum (by positivity) S hh
  have hf : ∑ i ∈ S, s i = ∑ i, s i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra hbad
    exact hn (mem_filter.mpr ⟨hi,hbad⟩)
  rw [hf,← hq] at ha
  exact ha.trans_eq (by ring)

theorem Budget.recover (hm : Budget M r W) (hw : 0 ≤ W)
    (hr : N.rank ≤ r) :
    nuclear N ≤ 8*W*height r + √r*√(mass (N-M)) := by
  obtain ⟨m,P,he,ho,hv⟩ := frame N
  have hr' (U : Matrix X Y ℝ) : (P*U).rank ≤ r :=
    (rank_le_card_height _).trans (by rw [Fintype.card_fin,he];exact hr)
  have hh := nuclear_add (P*M) (P*(N-M))
  rw [← Matrix.mul_add,add_sub_cancel,hv] at hh
  exact hh.trans (add_le_add (Budget.trace hm hw P ho (hr' _))
    ((rank_mass _ (hr' _)).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (contract P ho _)) (sqrt_nonneg _))))

end LogRank.Spectrum

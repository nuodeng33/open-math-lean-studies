module

public import LogRank.TwiceBase

/-! Pairing the unshuffle of a square with two copies of a moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset Matrix Jet Square Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {k d : ℕ}

private theorem short_slice (h : k ≤ d) {p : Key Z d → ℝ} (hp : DegreeLE p k)
    (a b : Key Z k) :
    Square.slice (truncate h p) a b =
      Square.slice p (embed Z h a) (embed Z h b) := by
  unfold Square.slice Matrix.mulVec dotProduct
  apply Fintype.sum_of_injective (embed Z h) (embed Z h).injective
  · intro w hw
    have hl : k < w.val.length := lt_of_not_ge fun h' => hw ⟨⟨w.val,h'⟩,rfl⟩
    rw [hp w hl,mul_zero]
  exact fun _ => rfl

private theorem paired_join (hd : k+k ≤ d) (h : k ≤ d) (v : Key Z d → ℝ)
    (a b c e : Key Z k) :
    ((pairMerge Z d)ᵀ *ᵥ Moment.tens v v)
      ((embed Z h a,embed Z h b),(embed Z h c,embed Z h e)) =
        joined hd v a c * joined hd v b e := by
  have hj (x y : Key Z k) :
      (∑ w, merge Z d w (embed Z h x,embed Z h y) * v w) = joined hd v x y :=
    merge_read (embed Z h x) (embed Z h y) ((Nat.add_le_add x.property y.property).trans hd) v
  rw [← hj,← hj]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,transpose_apply,pairMerge,
    of_apply,Moment.tens,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem slice_in_range (h : k ≤ d) {p : Key Z d → ℝ} (hp : DegreeLE p k)
    {a b : Key Z d} (hn : Square.slice p a b ≠ 0) :
    (a,b) ∈ Set.range ((embed Z h).prodMap (embed Z h)) := by
  have hl : a.val.length + b.val.length ≤ k :=
    le_of_not_gt fun he => hn (slice_shrink hp a b he)
  exact ⟨(⟨a.val,by omega⟩,⟨b.val,by omega⟩),rfl⟩

theorem full_cut_pair (hd : k+k ≤ d) (h : k ≤ d) {p : Key Z d → ℝ}
    (hp : DegreeLE p k) (v : Key Z d → ℝ) :
    let S : Op Z k := Matrix.of (Square.slice (truncate h p))
    let A := joined hd v
    (concat p p) ⬝ᵥ mix v v =
      ∑ i, ∑ j, S i j * (A * S * Aᵀ) i j := by
  intro S A
  let f := (embed Z h).prodMap (embed Z h)
  let g := f.prodMap f
  rw [mix,adjoint,transpose_transpose,cut_concat hp hp hd,dotProduct_comm,
    adjoint,dotProduct_comm,dotProduct]
  symm
  trans ∑ t : Duo Z k × Duo Z k,
    S t.1.1 t.1.2 * S t.2.1 t.2.2 * (A t.1.1 t.2.1 * A t.1.2 t.2.2)
  · simp only [Fintype.sum_prod_type,Matrix.mul_apply,transpose_apply,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply Fintype.sum_of_injective g g.injective
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ hg
    change (Square.slice p a b * Square.slice p c e) * _ = 0
    by_cases ha : Square.slice p a b = 0
    · rw [ha,zero_mul,zero_mul]
    by_cases hc : Square.slice p c e = 0
    · rw [hc,mul_zero,zero_mul]
    obtain ⟨i,hi⟩ := slice_in_range h hp ha
    obtain ⟨j,hj⟩ := slice_in_range h hp hc
    exact (hg ⟨(i,j),Prod.ext hi hj⟩).elim
  rintro ⟨⟨a,b⟩,⟨c,e⟩⟩
  change Square.slice (truncate h p) a b * Square.slice (truncate h p) c e *
    (joined hd v a c * joined hd v b e) = _
  rw [short_slice h hp,short_slice h hp,← paired_join hd h]
  rfl

end LogRank.PairTest

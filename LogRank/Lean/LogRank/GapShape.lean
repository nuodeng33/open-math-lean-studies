module

public import LogRank.GapSquare

/-! At length two only the empty Hankel column can reach the shared output. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {v : Key Z 2 → ℝ} {P H C : Op Z 2} {s : ℝ}

omit [Fintype Z] in
theorem pos_word {a : Key Z 2} (h : a ≠ empty Z 2) : 1 ≤ a.val.length := by
  by_contra! hzero
  exact h (Subtype.ext (List.length_eq_zero_iff.mp (by omega : a.val.length = 0)))

theorem top_hankel (h : H = hankel v * C) (w : Key Z 2) (hw : w.val.length = 2)
    (o : Key Z 2) :
    H w o = v w * C (empty Z 2) o := by
  have he : w ≠ empty Z 2 := by
    intro he
    rw [he] at hw
    contradiction
  rw [h,Matrix.mul_apply,sum_eq_single (empty Z 2)]
  · rw [hankel,of_apply,ite_eq_right he]
    have hb : w.val.length + (empty Z 2).val.length ≤ 2 :=
      by change w.val.length + 0 ≤ 2; omega
    have hh : ((merge Z 2)ᵀ *ᵥ v) (w,empty Z 2) = v (Jet.append w (empty Z 2) hb) :=
      merge_read _ _ hb v
    rw [hh,show Jet.append w (empty Z 2) hb = w from
      Subtype.ext (List.append_nil w.val)]
  · intro b _ hb
    have := pos_word hb
    rw [hankel,of_apply,ite_eq_right he,merge_zero_long _ _ (by omega),zero_mul]
  exact fun hn => False.elim (hn (mem_univ _))

def edge (v : Key Z 2 → ℝ) (i j : Key Z 2) :=
  ((merge Z 2)ᵀ *ᵥ v) (i,j) * (present i * present j)

theorem shared_top (h : H = hankel v * C) (i j o : Key Z 2) :
    shared H o (i,j) = edge v i j * C (empty Z 2) o := by
  rw [shared_entry,edge]
  by_cases h0 : i = empty Z 2 ∨ j = empty Z 2
  · rcases h0 with rfl|rfl <;> simp [present]
  push Not at h0
  have hi := pos_word h0.1
  have hj := pos_word h0.2
  have hm : (Hᵀ * merge Z 2) o (i,j) =
      ((merge Z 2)ᵀ *ᵥ v) (i,j) * C (empty Z 2) o := by
    simp only [Matrix.mul_apply,transpose_apply,mulVec,dotProduct,Finset.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w.val = i.val ++ j.val
    · have hlen := congrArg List.length hw
      rw [List.length_append] at hlen
      have := w.property
      rw [top_hankel h w (by omega)]
      ring
    rw [merge_zero _ _ _ hw]
    ring
  rw [hm]
  ring

end LogRank.Gap

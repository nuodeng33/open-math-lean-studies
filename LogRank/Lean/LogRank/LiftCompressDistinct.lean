module

public import LogRank.LiftCompressModel

/-! Convert injective sums back to polynomials, then compress each old monomial. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.Blocks

open Finset Matrix Jet
open scoped Classical

variable {I : Type} [Fintype I] {b d s : ℕ}

omit [Fintype I] in
private theorem last_block (L : List (List I)) (hl : 0 < L.length) :
    ∃ K u, L = K ++ [u] := by
  cases L using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton K u => exact ⟨K,u,rfl⟩

theorem distinct_realized (L : List (List I)) (hp : proper L) (ht : total L ≤ b)
    (hd : L.length ≤ d) :
    Model b d s L.length (fun _ x => distinct x L univ) := by
  generalize he : L.length = n
  induction n generalizing L with
  | zero =>
    have hl := List.length_eq_zero_iff.mp he
    subst L
    exact Model.one
  | succ n ih =>
    obtain ⟨K,u,rfl⟩ := last_block L (by omega)
    rw [List.length_append,List.length_singleton] at he hd
    rw [total_last] at ht
    obtain ⟨hK,hu⟩ := (proper_last _ _).mp hp
    have hlen : K.length = n := by omega
    have hleft := ih K hK (by omega) (by omega) hlen
    have hright := Model.word (s := s) u (by omega : u.length ≤ b) hu (by omega : 1 ≤ d)
    have hsum : Model b d s n (fun _ x =>
        ((mergeEach u K).map fun J => distinct x J univ).sum) := by
      apply Model.list (mergeEach u K) (fun J _ x => distinct x J univ)
      intro J hJ
      obtain ⟨hp',hlen',ht'⟩ := merge_shape hK hJ
      exact ih J hp' (ht'.trans_le ht) (by omega) (hlen'.trans hlen)
    apply ((hleft.mul hright (by omega)).sub (hsum.mono (by omega))).eq
    intro h _ x
    rw [distinct_step,add_sub_cancel_right]

theorem word_with_blocks (hd : s ≤ d) (w : List I) (L : List (List I))
    (hp : proper L) (ht : total L + w.length ≤ b) :
    Model b d s s (fun _ x => distinct x L univ * value (∑ i, x i) w) := by
  induction w generalizing L with
  | nil =>
    by_cases hl : L.length ≤ s
    · apply ((distinct_realized L hp (by omega) (hl.trans hd)).mono hl).eq
      intro h _ x
      simp [value]
    apply Model.zero.eq
    intro h hh x
    rw [distinct_zero x L univ (by rw [card_univ,Fintype.card_fin]; omega),zero_mul]
  | cons a w ih =>
    rw [List.length_cons] at ht
    have hfirst := ih (L ++ [[a]]) ((proper_last _ _).mpr ⟨hp,by simp⟩)
      (by rw [total_last,List.length_singleton]; omega)
    have hrest : Model b d s s (fun _ x =>
        ((mergeEach [a] L).map fun J => distinct x J univ * value (∑ i, x i) w).sum) := by
      apply Model.list (mergeEach [a] L)
        (fun J _ x => distinct x J univ * value (∑ i, x i) w)
      intro J hJ
      obtain ⟨hp',_,ht'⟩ := merge_shape hp hJ
      exact ih J hp' (by rw [ht',List.length_singleton]; omega)
    apply (hfirst.add hrest).eq
    intro h _ x
    have hv : value (∑ i, x i) (a :: w) =
        powerSum x univ [a] * value (∑ i, x i) w := by
      simp only [value,powerSum,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,Finset.sum_apply]
    rw [hv,← mul_assoc,distinct_step,add_mul,List.sum_map_mul_right]

end LogRank.NilTest.Blocks

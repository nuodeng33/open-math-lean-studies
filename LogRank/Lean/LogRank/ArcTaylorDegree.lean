module

public import LogRank.ArcSpace

/-! Every marked contraction uses at least its minimum column degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Taylor

open Finset Matrix Jet Compression
open scoped Classical
variable {Z I : Type} [Fintype Z] {d k s h m b n : ℕ}
    {M : Matrix (Key Z d) I ℝ} {f : Coef Z d}

theorem cuts_support (hm : ∀ i (w : Key Z d), w.val.length < m → M w i = 0)
    (hf : ∀ w : Key Z d, k < b + w.val.length → f w = 0)
    (y : Tape I n) (w : Key Z d) (hw : k < b + m*n + w.val.length) :
    cuts M f n y w = 0 := by
  induction n generalizing b f with
  | zero => rw [cuts]; exact hf w (by simpa using hw)
  | succ n ih =>
    rw [cuts]
    apply ih (b := b+m) _ _ (by rw [Nat.mul_succ] at hw; omega)
    intro a ha
    rw [takeCol]
    refine sum_eq_zero fun c _ => ?_
    by_cases hc : c.val.length < m
    · rw [hm _ _ hc,zero_mul]
    apply mul_eq_zero_of_right
    rw [slice,mulVec,dotProduct]
    refine sum_eq_zero fun u _ => ?_
    by_cases hu : c.val.length + a.val.length = u.val.length
    · rw [hf u (by omega),mul_zero]
    rw [cut_length _ _ _ hu,zero_mul]

theorem cuts_pruned (hm : ∀ i (w : Key Z d), w.val.length < m → M w i = 0)
    (hf : DegreeLE f k) (y : Tape I n) : DegreeLE (cuts M f n y) (k-m*n) := by
  intro w hw
  exact cuts_support (k := k) (b := 0) hm (fun a ha => hf a (by omega)) y w (by omega)

theorem cuts_excess (hm : ∀ i (w : Key Z d), w.val.length < m → M w i = 0)
    (hf : DegreeLE f k) (y : Tape I n) (hn : k < m*n) : cuts M f n y = 0 :=
  funext fun w => cuts_support (k := k) (b := 0) hm
    (fun a ha => hf a (by omega)) y w (by omega)

theorem cuts_degree (hm : ∀ i, M (empty Z d) i = 0)
    (hf : DegreeLE f k) (hk : h+s = k) (p : Tape I h) : DegreeLE (cuts M f h p) s := by
  have ha (i : I) (w : Key Z d) (hw : w.val.length < 1) : M w i = 0 := by
    have he : w = empty Z d := Subtype.ext (List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw))
    rw [he,hm]
  simpa only [one_mul,show k-h = s by omega] using cuts_pruned ha hf p

end LogRank.Square.Fast.Arc.Taylor

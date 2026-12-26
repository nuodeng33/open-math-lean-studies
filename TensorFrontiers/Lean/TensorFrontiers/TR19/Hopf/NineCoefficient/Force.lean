module

public import TensorFrontiers.TR19.Hopf.FiveTest.Doubling

/-!
# Extracting the fifth power from a block of seven characters

If a coordinate occurs only in the current seven equal characters and
its required exponent is five, it must account for the group of four and
the single character. Only the group of two can use another coordinate.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Hopf.NineCoefficient

open Borsuk Many FiveTest

variable {k : ℕ}

def seven (r : Rule k) (L : List (Rule k)) : List (Rule k) :=
  r :: r :: r :: r :: r :: r :: r :: L

private theorem missing (t : Fin k) (L : List (Rule k))
    (hl : ∀ r ∈ L, r t = false) (e : Exps k) (he : 0 < e t) :
    Many.coeff L e = 0 := by
  induction L generalizing e with
  | nil =>
    rw [Many.coeff, ite_eq_right_iff]
    exact fun h => (he.ne' (h t)).elim
  | cons r L ih =>
    rw [Many.coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rename_i hi
      have hne : t ≠ i := by
        rintro rfl
        exact Bool.false_ne_true ((hl r (by simp)).symm.trans hi.1)
      apply ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      simpa [Many.lower, hne] using he
    rfl

private theorem tail_bound (r : Rule k) (t : Fin k) (s a : ℕ) (g : Exps k → Bit)
    (hg : ∀ e : Exps k, a < e t → g e = 0) (e : Exps k) (he : s + a < e t) :
    step r s g e = 0 := by
  rw [step]
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · apply hg
    unfold dropBy
    split <;> omega
  rfl

private theorem at_top (r : Rule k) (t : Fin k) (s a : ℕ) (hr : r t = true)
    (g : Exps k → Bit) (hg : ∀ e : Exps k, a < e t → g e = 0)
    (e : Exps k) (he : s ≤ e t) (ha : a < e t) :
    step r s g e = g (dropBy e s t) := by
  rw [step, Fintype.sum_eq_single t, ite_eq_left (And.intro hr he)]
  intro i hi
  split
  · apply hg
    simpa [dropBy, Ne.symm hi] using ha
  rfl

private theorem combine_drops (e : Exps k) (i t : Fin k) :
    dropBy (dropBy (dropBy e 4 t) 2 i) 1 t = dropBy (dropBy e 5 t) 2 i := by
  funext j
  unfold dropBy
  split_ifs <;> rfl

theorem force_fifth (r : Rule k) (t : Fin k) (L : List (Rule k))
    (hr : r t = true) (hl : ∀ u ∈ L, u t = false) (e : Exps k) (he : e t = 5) :
    Many.coeff (seven r L) e = step r 2 (Many.coeff L) (dropBy e 5 t) := by
  have h0 := missing t L hl
  have h1 := tail_bound r t 1 0 (Many.coeff L) h0
  have h3 := tail_bound r t 2 1 (step r 1 (Many.coeff L)) h1
  rw [seven, four, pair, single,
    at_top r t 4 3 hr _ h3 e (by omega) (by omega)]
  conv_lhs => rw [step]
  conv_rhs => rw [step]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = t
  · subst i
    simp [dropBy, he]
  have h4 : dropBy e 4 t i = e i := by simp [dropBy, hi]
  have h5 : dropBy e 5 t i = e i := by simp [dropBy, hi]
  rw [h4, h5]
  split
  · have he' : dropBy (dropBy e 4 t) 2 i t = 1 := by
      simp [dropBy, Ne.symm hi, he]
    rw [at_top r t 1 0 hr _ h0 (dropBy (dropBy e 4 t) 2 i) (by omega) (by omega),
      combine_drops e i t]
  rfl

end TensorFrontiers.TR19.Hopf.NineCoefficient

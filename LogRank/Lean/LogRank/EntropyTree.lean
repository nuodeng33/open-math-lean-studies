module

public import LogRank.EntropySplit

/-! Charging a deterministic tree on an arbitrary input rectangle.
The two children are charged under the original priors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

open LogRankConjecture

def cut (S : Finset X) (g : X → Bool) (c : Bool) := S.filter (fun i => g i = c)

omit [Nonempty X] in
theorem weight_cut (p : X → ℝ) (S : Finset X) (g : X → Bool) :
    weight p (cut S g false) + weight p (cut S g true) = weight p S := by
  classical
  simp only [weight,← add_div,cut,sum_filter]
  rw [← sum_add_distrib]
  apply congrArg (fun z : ℝ => z / Fintype.card X)
  exact sum_congr rfl fun x _ => by cases g x <;> simp

omit [Nonempty X] [Nonempty Y] in
theorem Pays.split {A B Z : X → Y → ℝ} {a d : ℕ} {w z t : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (he : w+z = t) (hc : A+B = Z)
    (hf : Pays p q A (work w a)) (hg : Pays p q B (work z d)) :
    Pays p q Z (work t (1+max a d)) := by
  rw [← he,← hc]
  exact ((hf.mono (work_mono hw (le_max_left a d))).add
    (hg.mono (work_mono hz (le_max_right a d)))).mono (work_split hw hz _)

theorem tree_on (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (P : Protocol X Y) (b : Bool) (S : Finset X) (T : Finset Y) :
    Pays p q (flag S T * yes P.eval b) (work (weight p S * weight q T) P.depth) := by
  classical
  induction P generalizing S T with
  | leaf c =>
    rw [Protocol.depth]
    by_cases hc : c=b
    · have he : flag S T * yes (Protocol.leaf c : Protocol X Y).eval b = flag S T := by
        funext x y
        simp [yes,Protocol.eval,hc]
      rw [he]
      exact Pays.flag h k _ _
    have he : flag S T * yes (Protocol.leaf c : Protocol X Y).eval b = 0 := by
      funext x y
      simp [yes,Protocol.eval,hc]
    rw [he]
    have hu := hp.weight_range S
    have hv := hq.weight_range T
    exact (Pays.zero p q).mono (mul_nonneg (mul_nonneg hu.1 hv.1)
      (by simp only [Nat.cast_zero,zero_mul,zero_sub,neg_nonneg]; exact
        Real.log_nonpos (mul_nonneg hu.1 hv.1) ((mul_le_of_le_one_left hv.1 hu.2).trans hv.2)))
  | sendLeft g next ih =>
    rw [Protocol.depth]
    refine Pays.split (mul_nonneg (hp.weight_range _).1 (hq.weight_range _).1)
      (mul_nonneg (hp.weight_range _).1 (hq.weight_range _).1) ?_ ?_
      (ih false (cut S g false) T) (ih true (cut S g true) T)
    · rw [← add_mul,weight_cut]
    funext x y
    cases hg : g x <;> simp [yes,Protocol.eval,hg,flag,cut]
  | sendRight g next ih =>
    rw [Protocol.depth]
    refine Pays.split (mul_nonneg (hp.weight_range _).1 (hq.weight_range _).1)
      (mul_nonneg (hp.weight_range _).1 (hq.weight_range _).1) ?_ ?_
      (ih false S (cut T g false)) (ih true S (cut T g true))
    · rw [← mul_add,weight_cut]
    funext x y
    cases hg : g y <;> simp [Protocol.eval,hg,flag,cut,yes]

theorem tree_pays (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (P : Protocol X Y) (b : Bool) :
    Pays p q (yes P.eval b) ((P.depth:ℝ)*Real.log 2) := by
  have he : flag univ univ * yes P.eval b = yes P.eval b := by
    funext x y
    simp [flag]
  have ht := tree_on hp hq h k P b univ univ
  rw [he] at ht
  simpa [work,weight,hp.total,hq.total] using ht

end LogRank.Signal

module

public import LogRank.JetConcatenate

/-! The recursive split sum is a positive linear combination on subwords. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable (u : List Z) (f g : List Z → List Z → ℝ)

theorem split_congr
    (he : ∀ a b, a.length + b.length = u.length → f a b = g a b) :
    splitSum u f = splitSum u g := by
  induction u generalizing f g with
  | nil => exact he [] [] rfl
  | cons z u ih =>
    rw [splitSum,splitSum]
    congr 1
    · apply ih
      intro a b hh
      exact he _ _ (by simp only [List.length_cons]; omega)
    apply ih
    intro a b hh
    exact he _ _ (by simp only [List.length_cons]; omega)

theorem split_add :
    splitSum u (fun a b => f a b + g a b) = splitSum u f + splitSum u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons z u ih =>
    simp only [splitSum,ih]
    ring

theorem split_mul (t : ℝ) :
    splitSum u (fun a b => f a b * t) = splitSum u f * t := by
  induction u generalizing f with
  | nil => rfl
  | cons z u ih =>
    simp only [splitSum,ih,add_mul]

theorem split_const (t : ℝ) :
    splitSum u (fun _ _ => t) = 2^u.length * t := by
  induction u with
  | nil => simp [splitSum]
  | cons z u ih =>
    rw [splitSum,ih,List.length_cons,pow_succ]
    ring

theorem split_nonneg (hf : ∀ a b, 0 ≤ f a b) :
    0 ≤ splitSum u f := by
  induction u generalizing f with
  | nil => exact hf _ _
  | cons z u ih =>
    rw [splitSum]
    exact add_nonneg (ih _ fun a b => hf _ _) (ih _ fun a b => hf _ _)

theorem split_sum {I : Type} (s : Finset I) (h : I → List Z → List Z → ℝ) :
    splitSum u (fun a b => ∑ i ∈ s, h i a b) = ∑ i ∈ s, splitSum u (h i) := by
  induction u generalizing h with
  | nil => rfl
  | cons z u ih =>
    rw [splitSum]
    simp only [splitSum,ih,sum_add_distrib]

theorem split_append (v : List Z) :
    splitSum (u ++ v) f =
      splitSum u (fun a b => splitSum v (fun x y => f (a ++ x) (b ++ y))) := by
  induction u generalizing f with
  | nil => rfl
  | cons z u ih =>
    simp only [List.cons_append,splitSum,ih]

end LogRank.Jet

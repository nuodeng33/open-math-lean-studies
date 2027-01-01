import ConeActionApproximate

namespace ConeAction

open MvPolynomial

variable {V X : Type*} [MeasurableSpace X] {R : Type*} [CommRing R]

structure Contribution (H : V → ℝ) (X : Type*) [MeasurableSpace X] (v : AddValuation R (WithTop ℝ))
    (p : V × V) (b : V × V → ℝ) (t γ : ℝ) (z : R) where
  tree : List (Piece H X)
  P : List (V × V)
  N : List (V × V)
  Z : List (V × V)
  pairs : List (V × V)
  matching : paired tree p (P ++ N ++ Z) pairs
  inactive : ∀ x ∈ Z, charge H x = 0
  reverse_cost : ∀ x ∈ N, charge H x ≤ 0
  over : ∀ x ∈ P, (1 - t) * charge H x ≤ b x
  nn : ∀ x ∈ N ++ Z, 0 ≤ b x
  alternative :
    (γ ≤ missed tree p P N Z ∧ γ ≤ total tree) ∨
      γ ≤ current H (N.map turn) + weight b (N ++ Z)
  actual : lower v (total tree + weight b (P ++ N ++ Z) - charge H p) z

variable {H : V → ℝ} {p : V × V} {v : AddValuation R (WithTop ℝ)}
    {b : V × V → ℝ} {t γ : ℝ} {z : R}

theorem term_filter (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 < γ)
    (u : Contribution H X v p b t γ z) :
    lower v ((1 - t) * γ - t * charge H p) z := by
  apply weaken u.actual
  rcases u.alternative with ⟨hr, he⟩ | hc
  · have h := exit_weight u.matching u.inactive u.over ht ht' u.reverse_cost u.nn hr he
    linarith only [h, mul_nonneg ht hg.le]
  · exact local_weight u.matching u.inactive u.over ht ht' u.nn hc

theorem obstruction {I J K : Type*} [Field K] [Fintype J] [TopologicalSpace R]
    {A : I → ℝ} {out : J → V × V} {P Q : J → MvPolynomial I K} {D : ℝ}
    {f : K →+* R} {x : I → R} (h : ∑ j, Q j * P j = 1)
    (hd : covers A (fun j => charge H (out j)) Q D)
    (hf : ∀ k, lower v 0 (f k)) (hb : ∀ i, lower v (-(t * A i)) (x i))
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 < γ)
    {S : J → Type*} (g : ∀ j, S j → R)
    (hc : ∀ a : ℝ, IsClosed {w | lower v a w})
    (hs : ∀ j, HasSum (g j) (-((eval₂Hom f x) (P j))))
    (hu : ∀ j i, Contribution H X v (out j) b t γ (g j i)) :
    (1 - t) * γ ≤ t * D :=
  required h hd hf hb ht g hc hs (fun j i => term_filter ht ht' hg (hu j i))

end ConeAction

module

public import LogRank.KelvinMixed

/-! Free transport with finitely many external labels. The quartic comparison costs three once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

variable {X : J → ℝ → FieldOf I}

theorem Budget.vector_second (h : Budget M d r T β c ε)
    (hx : ∀ j, Free M d r T β c (X j)) (hf : ∀ j t, Within d (X j t))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    vsq d (fun j => warm β c s (X j s)) ≤
      exp (2*ε*(t-s)) * vsq d (fun j => warm β c t (X j t)) := by
  rw [vsq,vsq,mul_sum]
  exact sum_le_sum fun j _ => h.second_le (hx j) (hf j) hs hst ht

theorem Budget.vector_fourth (h : Budget M d r T β c ε)
    (hx : ∀ j, Free M d r T β c (X j)) (hf : ∀ j t, Within k (X j t))
    (hk : k+k ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    total4 d (fun j => warm β c s (X j s)) ≤
      3*exp (8*ε*(t-s)) * total4 d (fun j => warm β c t (X j t)) := by
  apply total4_le (exp_pos _).le
  intro e
  let Y (u) := draw (fun j => X j u) e
  have hy : Free M d r T β c Y := free_sum hx hf (fun j => Positive.sign (e j))
  have hw (u) : Within k (Y u) :=
    Within.sum _ fun j _ => (hf j u).smul _
  have he (u) : warm β c u (Y u) = draw (fun j => warm β c u (X j u)) e :=
    warm_sum β c u (fun j => X j u) (fun j => Positive.sign (e j)) univ
  simpa only [fourth,he] using h.fourth_le hy hw hk hs hst ht

end LogRank.Kelvin

module

public import LogRank.PolarUpgrade

/-! Starting from an adaptive margin of at least two to the minus n, the fractions become uniformly three fifths for eighteen n plus twelve bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

theorem Adaptive.rise (h : Adaptive f u c) (hu : 0 < u) (hw : u ≤ 1)
    (ht : 3*(1-u) ≤ 2*u*(9/8)^k) :
    Adaptive f (3/5) (c+3*k) := by
  induction k generalizing u c with
  | zero =>
    rw [pow_zero] at ht
    exact h.weaken (by linarith) (by omega)
  | succ k ih =>
    obtain ⟨h₀,h₁⟩ := inside hu hw
    exact (ih (h.step hu hw) h₀ h₁ (scale hu hw ht)).weaken le_rfl (by omega)

theorem level (h : Adaptive f u c) (hu : 1 ≤ u*2^n) :
    Frequent f (3/5) (3/5) (c+18*n+12) := by
  have hp : 0 < u := pos_of_mul_pos_left (zero_lt_one.trans_le hu) (by positivity)
  obtain ⟨x,y,hx,hy,hu',_⟩ := h ∅ ∅
  have hw : u ≤ 1 := by linarith
  have ht : 3*(1-u) ≤ 2*u*(9/8)^(6*n+4) := by
    rw [pow_add,pow_mul]
    have hs : (2:ℝ)^n ≤ ((9/8)^6)^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have ht := hu.trans (mul_le_mul_of_nonneg_left hs hp.le)
    linarith only [ht,hp]
  exact (h.rise hp hw ht).uniform.weaken le_rfl le_rfl (by omega)

end LogRank.Polar

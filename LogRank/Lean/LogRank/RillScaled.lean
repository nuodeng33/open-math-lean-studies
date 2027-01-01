module

public import LogRank.RillSpan

/-! The estimate on the whole field is unchanged while the remainder improves with the requested precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

open Fire
variable {Z : Type} [Fintype Z] {D d N m : ℕ} {u : Coef Z D} {L s t : ℝ}
variable {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)}

theorem scaled_sum (hu : central u) (hd : 0 < d) (hL : 0 < L)
    (p : ℕ) (hp : 1 ≤ p) (hs : 2 ≤ span L p)
    (hm : (d:ℝ) ≤ ((span L p)^2)^(16^(p+1)))
    (ht : t ≤ bandTime (N+1))
    (hy : Within d Y) (hh : ∀ i, Within (d-1) (H i)) :
    |bracket d Y (∑ n ∈ range d, actual u d L N t H n)| ≤
      ((1/(p:ℝ))^2 * ((2:ℝ)^160)⁻¹) * √(sqMean d Y + load d (timeG u N t) Y) * √(vsq d H) := by
  have hw₀ : 2 ≤ windowScale L p := hs.trans
    (mul_le_of_le_one_left (by unfold windowScale; positivity)
      (pow_le_one₀ (gap hp).1.le (gap hp).2))
  rw [bracket_sum_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (span_fee hL hw₀ d) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun n hn => ?_
  have w := actual_windows hu hd hL ht (mem_range.mp hn)
  refine (w.all hs p hm hy hh).trans_eq ?_
  rw [costUnit]
  ring

structure Bound (u : Coef Z D) (d : ℕ) (L : ℝ) (N : ℕ) (t δ : ℝ) : Prop where
  base : FireEstimate u d L N t
  remainder : ∀ {Y : FieldOf (Key Z D)} {H : Key Z D → FieldOf (Key Z D)},
    Within d Y → (∀ i, Within (d-1) (H i)) →
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let g₀ := fun i => g (band u N i) t
    |bracket d Y (fire (changeProduct (Q u)) d w (nozzle (√(d:ℝ)*L) V₀) V₀
      (fun i => ((√(b₀ i) : ℝ):ℂ) • H i) -
      raiseOne (fun i => (V₀ i:ℂ) • (((√(b₀ i) : ℝ):ℂ) • H i)))| ≤
      (δ^2*((2:ℝ)^160)⁻¹) * √(sqMean d Y + load d g₀ Y) * √(vsq d H)

theorem estimate (hm : 1 ≤ m) (hu : central u) (hd : 0 < d)
    (hL : (2:ℝ)^6400 ≤ L) (hc : 2^400*((m:ℝ)+1)^6 ≤ L)
    (hpow : (d:ℝ) ≤ L^(m+1)) (ht : t ≤ bandTime (N+1)) :
    Bound u d L N t (1/m) := by
  obtain ⟨h₀,h₁⟩ := span_room hm hL hc hpow
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hle : span L m ≤ windowScale L m :=
    mul_le_of_le_one_left (by unfold windowScale; positivity)
      (pow_le_one₀ (gap hm).1.le (gap hm).2)
  constructor
  · apply fire_estimate_windows hu hd hl m (h₀.trans hle) _ ht
    exact h₁.trans (by
      have : 0 ≤ span L m := by linarith only [h₀]
      gcongr)
  intro Y H hy hh
  dsimp only
  rw [fire_eq _ _ _ _ _ _ hh,add_sub_cancel_left]
  exact scaled_sum hu hd hl m hm h₀ h₁ ht hy hh

end LogRank.Square.Fast.Brook.Rill

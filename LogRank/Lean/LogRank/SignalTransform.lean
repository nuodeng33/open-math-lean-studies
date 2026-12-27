module

public import LogRank.InteractionSquare

/-! The finite Gibbs variational identity for an arbitrary strictly
positive reference law. No constraint on the support of the alternative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def transform (p g : X → ℝ) := Real.log (avg (fun x => p x*Real.exp (g x)))

def tiltedLaw (p g : X → ℝ) := gibbs (fun x => 4*(g x + Real.log (p x)))

theorem tiltedLaw_law (p g : X → ℝ) : Law (tiltedLaw p g) := gibbs_law _

theorem tiltedLaw_pos (p g : X → ℝ) (x : X) : 0 < tiltedLaw p g x := gibbs_pos _ _

theorem transform_identity (h : ∀ x, 0 < p x) (g : X → ℝ) (hu : Law u) :
    avg (fun x => u x*g x) - relative u p =
      transform p g - relative u (tiltedLaw p g) := by
  let L (x : X) := 4*(g x + Real.log (p x))
  have he : normExp L = avg (fun x => p x * Real.exp (g x)) := by
    unfold normExp
    apply congrArg avg
    funext x
    unfold L
    rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.exp_add,Real.exp_log (h x),
      mul_comm]
  have hh : priceAt L u = 4*(avg (fun x => u x*g x) - relative u p) := by
    have hj : avg (fun x => u x * L x) =
        4*(avg (fun x => u x*g x) + avg (fun x => u x*Real.log (p x))) := by
      simp only [avg,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
      apply congrArg (fun z : ℝ => z / Fintype.card X)
      exact sum_congr rfl fun _ _ => by unfold L; ring
    rw [priceAt,hj,relative]
    ring
  rw [priceAt_eq L hu,he] at hh
  change _ = Real.log (avg (fun x => p x*Real.exp (g x))) - relative u (gibbs L)
  linarith only [hh]

theorem transform_le_iff (h : ∀ x, 0 < p x) (g : X → ℝ) (c : ℝ) :
    transform p g ≤ c ↔ ∀ u, Law u → avg (fun x => u x*g x) ≤ c + relative u p := by
  constructor
  · intro he u hu
    have hs := hu.relative_nonneg (tiltedLaw_law p g) (tiltedLaw_pos p g)
    linarith only [he,hs,transform_identity h g hu]
  intro he
  have hs := transform_identity h g (tiltedLaw_law p g)
  rw [relative_self] at hs
  linarith only [hs,he _ (tiltedLaw_law p g)]

end LogRank.Signal

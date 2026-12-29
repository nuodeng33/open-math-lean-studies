module

public import LogRank.PairMomentOuter

/-! A signed empirical form is controlled by its absolute-weight second moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Z] {z u v : Matrix X Z ℝ} {g h : X → ℝ}
  {P Q M : Matrix Z Z ℝ}

theorem cs_weight (g l r : X → ℝ) :
    mean (fun x => g x*(l x*r x)) ^ 2 ≤
      mean (fun x => |g x| * (l x)^2) * mean (fun x => |g x| * (r x)^2) := by
  let h := fun x => √|g x|
  have he : |mean (fun x => g x*(l x*r x))| ≤
      mean (fun x => h x* |l x| * (h x* |r x|)) := by
    apply (abs_mean _).trans_eq
    apply eq_of
    intro x
    rw [abs_mul,abs_mul,mul_mul_mul_comm,show h x*h x = |g x| from
      Real.mul_self_sqrt (abs_nonneg _)]
  have hv := (sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans he)] :
      |mean (fun x => g x*(l x*r x))| ≤ |mean (fun x => h x* |l x| * (h x* |r x|))|)).trans
    (cs_avg (fun x => h x* |l x|) (fun x => h x* |r x|))
  simpa only [h,mul_pow,sq_abs,Real.sq_sqrt (abs_nonneg _)] using hv

theorem short (hh : ∀ v, mean (fun i => |g i| * (v ⬝ᵥ z i)^2) ≤ a*(v ⬝ᵥ v)) :
    opLE (outer z z g) a := by
  intro v
  let w := outer z z g *ᵥ v
  have hv : (w ⬝ᵥ w)^2 ≤ a*(w ⬝ᵥ w)*(a*(v ⬝ᵥ v)) := by
    apply le_trans _ (mul_le_mul (hh w) (hh v)
      (nn_of fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      ((nn_of fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans (hh w)))
    change (w ⬝ᵥ outer z z g *ᵥ v)^2 ≤ _
    rw [link]
    exact cs_weight g (fun i => w ⬝ᵥ z i) (fun i => v ⬝ᵥ z i)
  change w ⬝ᵥ w ≤ _
  rcases (nn w).eq_or_lt with hu|hu
  · exact hu.ge.trans (mul_nonneg (sq_nonneg _) (nn _))
  apply le_of_mul_le_mul_left _ hu
  linarith only [hv]

theorem signed [Nonempty X] (hz : Band z a b ε n) (he : 0 ≤ ε) (hg : ∀ i, |g i| ≤ 1) :
    mass (outer z z g) ≤ a*(|mean g|+2*ε+4*PairLaw.tiny n) := by
  have hd : opLE (outer z z g) a := by
    apply short
    intro v
    apply le_trans _ (hz.flat _)
    exact PairLaw.mono fun i => mul_le_of_le_one_left (sq_nonneg _) (hg i)
  rw [price]
  exact hz.signed he hd hz.pos.le hg

end LogRank.PairMoment

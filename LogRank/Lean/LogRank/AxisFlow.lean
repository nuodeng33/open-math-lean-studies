module

public import LogRank.AxisFlowProbe
public import LogRank.AxisFlowBlock

/-! A common time cutoff on the primary Hankel frame and the supplementary rectangular slab. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.AxisFlow

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook Real
open scoped Classical
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
    {V : Matrix I J ℝ} {F : Matrix I I ℝ}
    {a N i o h : ℕ} {κ t n : ℝ}

open Square.Fast.Sobolev

theorem primary_turn {u : Coef Z h} (hu : central u) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass (kernel u) ≤ 1) (hi : i ≤ N+1) (ho : o ≤ N) :
    let V := kernel u
    let f := clock V 1 κ N
    Cost (Exchange.turn (exactBand f o * changeProduct (axes V) *
      kronecker (exactBand f i) (1 : Op Z h))) (2^19 * ((16:ℝ)^o / 16^i)^2) := by
  simpa only [Nat.mul_one] using band_turn (Helio.kernel_rotation hu) (Or.inl rfl) hk hm hi ho

theorem secondary_turn {r : ℕ} (z : Fin r → Coef Z h) (c : ℝ)
    (hz : ∀ k, central (z k)) (hk : 0 < κ)
    (hm : κ^2 * Angle.mass (Mica.slab kernel z c) ≤ 1)
    (hi : i ≤ N+1) (ho : o ≤ N) :
    let V := Mica.slab kernel z c
    let f := clock V 2 κ N
    Cost (Exchange.turn (exactBand f o * changeProduct (axes V) *
      kronecker (exactBand f i) (1 : Op Z h))) (2^19 * ((16:ℝ)^o / 16^i)^4) :=
  band_turn (Helio.slab_rotation z c hz) (Or.inr rfl) hk hm hi ho

theorem unscaled_clock (u : Coef Z h) (N : ℕ) :
    clock (kernel u) 1 1 N = band u N := by
  have h : cutoff 1 1 = reg := by
    funext k
    rw [cutoff,Nat.one_mul,mul_one,reg,amp_pow]
  unfold clock
  rw [h]
  rfl

end LogRank.AxisFlow

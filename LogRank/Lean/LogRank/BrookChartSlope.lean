module

public import LogRank.BrookChartInverse

/-! First variations of the implicit symbol have the same triangular equation at all orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


variable {a : ℝ → I → R} {u : ℝ → I → ℝ} {w : I → ℝ}

theorem build_tangent [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (h : Law M) (ha : Tangent a x t) (hu : ∀ i, HasDerivAt (fun s => u s i) (w i) t)
    (hv : Deep P 1 (a t)) (hx : Deep P 1 x) (n : ℕ) :
    ∃ z, Tangent (fun s => build M d (u s) (a s) n) z t ∧ Deep P 1 z := by
  induction n with
  | zero => exact ⟨_,Tangent.const _,Deep.zero _ _⟩
  | succ n ih =>
    obtain ⟨z,hz,hz'⟩ := ih
    have he := hv.build_pos M d (u t) n
    have ht := (ha.sub ((hz.series_of h he hz' hd hp).sub hz)).tint_of hu
    refine ⟨_,ht,?_⟩
    exact ((hv.sub ((he.series_pos M d).sub he)).tint_of w).add
      ((hx.sub ((hz'.add ((hz'.fused (he.series_pos M d) M).lower (by decide))).sub
        hz')).tint_of _)

def Responds (M : Matrix I (I × I) ℝ) (d : ℕ) (w : I → ℝ) (u x v : I → R) : Prop :=
  v + tint w (fuse M v (series M d u)) = x

theorem chart_tangent [FiniteDimensional ℝ R] (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (h : Law M) (ha : Tangent a x t) (hu : ∀ i, HasDerivAt (fun s => u s i) ((w*u t) i) t)
    (hv : ∀ s, Deep P 1 (a s)) (hx : Deep P 1 x) :
    ∃ z, Tangent (fun s => chart M d (u s) (a s)) z t ∧ Deep P 1 z ∧
      Responds M d (u t) (chart M d (u t) (a t))
        (tint w (chart M d (u t) (a t)) + tint (u t) x) z := by
  let A := fun s => chart M d (u s) (a s)
  obtain ⟨z,hz,hz'⟩ := build_tangent hd hp h ha hu (hv t) hx d
  have ht : Tangent A z t := hz
  refine ⟨z,ht,hz',?_⟩
  have hr := (ha.sub ((ht.series_of h ((hv t).chart_pos M d (u t)) hz' hd hp).sub ht)).tint_of hu
  have hc : (fun s => tint (u s) (a s - (series M d (A s)-A s))) = A :=
    funext fun s => (chart_fixed (hv s) hd hp M (u s)).symm
  rw [hc,tint_mul,show tint (u t) (a t - (series M d (A t)-A t)) = A t from
    congrFun hc t,add_sub_cancel_left,tint_sub] at hr
  have he := ht.unique hr
  unfold Responds
  change z + tint (u t) (fuse M z (series M d (A t))) = tint w (A t) + tint (u t) x
  rw [← add_sub_assoc] at he
  exact eq_sub_iff_add_eq.mp he

end LogRank.Square.Fast.Brook

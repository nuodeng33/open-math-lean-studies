module

public import LogRank.IrisChart

/-! A linear mark in the original alphabet and the corresponding moving mark. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}
variable {M : Matrix I (I × I) ℝ} {w v : I → ℝ}
variable {t : ℝ} {w₀ v₀ : ℝ → I → ℝ} {b a : I → ℝ}

def insertMark (L : R →ₗ[ℝ] ℝ) : R →ₗ[ℝ] (R →ₗ[ℝ] ℝ) where
  toFun := wordShift L
  map_add' u v := by ext; simp [wordShift_apply,add_mul]
  map_smul' c u := by ext; simp [wordShift_apply]

def residue (d : ℕ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (x : I → R)
    (M : Matrix I (I × I) ℝ) (w v : I → ℝ) (i : I) : FieldOf I :=
  moved d L r x M w v ((r • x) i - (r • series M d (chart M d w x)) i)

theorem residue_split (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hr : r ≠ 0) (hv : ∀ i, v i ≠ 0) (L : R →ₗ[ℝ] ℝ)
    (M : Matrix I (I × I) ℝ) (w : I → ℝ) (i : I) :
    residue d L r x M w v i =
      (r:ℂ) • moved d L r x M w v (x i) -
        liftSeries M d r v (picture M d r w v x L) i := by
  rw [residue,moved_show,moved_show,picture,
    liftSeries_one (hx.chart_pos M d w) hp hr hv,Pi.smul_apply,← showAt_smul]
  exact map_sub (display d L (tone r v (chart M d w x))) _ _

theorem residue_end (hx : Deep P 1 x) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (L : R →ₗ[ℝ] ℝ) (M : Matrix I (I × I) ℝ) (r : ℝ) (v : I → ℝ) (i : I) :
    residue d L r x M (fun _ => 1) v i = 0 := by
  rw [residue,chart_terminal hx hd hp,sub_self,moved_show,showAt_zero]

variable [FiniteDimensional ℝ R]

theorem marked_motion (hd : 0 < d) (hp : P^(d+1) = ⊥) (hm : Law M)
    (hx : Deep P 1 x) (hr : r ≠ 0) (hn : ∀ i, v₀ t i ≠ 0)
    (hw : ∀ i, HasDerivAt (fun s => w₀ s i) ((b*w₀ t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v₀ s i) ((a*v₀ t) i) t)
    (L : R →ₗ[ℝ] ℝ) {z : ℝ → R} {z' : R} (hz : Tangent z z' t) :
    Tangent (fun s => moved d L r x M (w₀ s) (v₀ s) (z s))
      (moved d L r x M (w₀ t) (v₀ t) z' +
        driver M d r (w₀ t) (v₀ t) b a (moved d L r x M (w₀ t) (v₀ t) (z t))) t :=
  drift_picture hd hp hm hx hw hv hr hn (hz.map (insertMark L))

end LogRank.Iris

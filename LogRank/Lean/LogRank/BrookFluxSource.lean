module

public import LogRank.BrookSplitSource
public import LogRank.BrookFlux
public import LogRank.BrookIntegralScale

/-! The lower endpoint term uses the very same input as the squared field. -/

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


variable {Z : Type} [Fintype Z] {f : Coef Z (k+k)} {D : I → R₁ Z (k+k)} {T r : ℝ}

def coupledInput (M : Matrix I (I × I) ℝ) (D : I → R₁ Z (k+k)) (T : ℝ)
    (β : I → ℕ) (s : ℝ) : I → R₂ Z k :=
  pathArg M (k+k) (left Z k ∘ D) (right Z k ∘ D) (fun i => W T (β i) s)

def coupledVelocity (M : Matrix I (I × I) ℝ) (D : I → R₁ Z (k+k)) (T : ℝ)
    (β : I → ℕ) (s : ℝ) : I → R₂ Z k :=
  let w := fun i => W T (β i) s
  let x := chart M (k+k) w D
  splitMark M (speed M (k+k) w (fun i => b (β i) s) x) (series M (k+k) x)

theorem coupled_deep (hx : Deep (positive₁ Z (k+k)) 1 D)
    (M : Matrix I (I × I) ℝ) (T : ℝ) (β : I → ℕ) (s : ℝ) :
    Deep (positive₂ Z k) 1 (coupledInput M D T β s) :=
  hx.word_left.path hx.word_right _ _ _

theorem coupled_velocity_deep (hx : Deep (positive₁ Z (k+k)) 1 D)
    (M : Matrix I (I × I) ℝ) (T : ℝ) (β : I → ℕ) (s : ℝ) :
    Deep (positive₂ Z k) 1 (coupledVelocity M D T β s) := by
  have hy := hx.chart_pos M (k+k) (fun i => W T (β i) s)
  have ha := hy.series_pos M (k+k)
  have hu := (hy.tint_of (fun i => b (β i) s)).resolve_of M (k+k)
    (fun i => W T (β i) s) (chart M (k+k) (fun i => W T (β i) s) D)
  exact (splitMark_deep M ha (hu.add ((hu.fused ha M).lower (by decide)))).lower (show 1 ≤ 2 by decide)

theorem coupled_velocity (hx : Deep (positive₁ Z (k+k)) 1 D) (hd : 0 < k+k)
    (hm : Law M) (T : ℝ) (β : I → ℕ) (s : ℝ) :
    Tangent (coupledInput M D T β) (coupledVelocity M D T β s) s := by
  have h := chart_drift hd (positive₁_pow Z (k+k)) hm hx
    (w:=fun a i => W T (β i) a) (b:=fun i => b (β i) s) (t:=s)
    (fun i => hasDerivAt_W T (β i) s)
  exact path_tangent_words hx hd hm h
    ((((hx.chart_pos M (k+k) _).tint_of _).resolve_of M _ _ _))

theorem coupled_source (hf : DegreeLE f k) (hx : Deep (positive₁ Z (k+k)) 1 D)
    (hd : 0 < k+k) (hm : Law M) (hr : r ≠ 0) (T : ℝ) (β : I → ℕ) (t : ℝ) (i : I) :
    let w := fun i => W T (β i) t
    let σ := fun i => V (β i) t
    (↑(weightMark r T (β i) t):ℂ) •
      showAt (k+k) (pair₂ f) (tone r σ (chart M (k+k) w (coupledInput M D T β t)))
        (coupledVelocity M D T β t i) =
      source M (k+k) r w σ (fun j => b (β j) t)
        (picture M (k+k) r w σ D (pair₁ f)) i := by
  let w := fun i => W T (β i) t
  let σ := fun i => V (β i) t
  let x := chart M (k+k) w D
  let B := speed M (k+k) w (fun i => b (β i) t) x
  let E := series M (k+k) x
  have he := showAt_splitMark hf hx hd hm w σ r B E i
  dsimp only
  have hv : ∀ i, σ i ≠ 0 := fun i => (V_pos _ _).ne'
  have h₁ := hx.chart_pos M (k+k) w
  rw [source,picture,surge_smul h₁ (positive₁_pow Z _) hr hv,
    liftSeries_smul h₁ (positive₁_pow Z _) hr hv,couple_scale]
  have ht := congrArg (fun p : FieldOf I => (↑(weightMark r T (β i) t):ℂ) • p) he
  apply ht.trans
  rw [smul_smul,smul_smul]
  congr 1
  rw [weightMark]
  push_cast
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp

end LogRank.Square.Fast.Brook

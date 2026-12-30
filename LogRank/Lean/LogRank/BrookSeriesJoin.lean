module

public import LogRank.BrookSeriesSlope
public import Mathlib.Analysis.Calculus.MeanValue

/-! Finite exponential addition by a constant coefficient equation with nilpotent generator. -/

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


section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem Tangent.line (x : E) : Tangent (fun s : ℝ => s • x) x t := by
  intro L
  simp only [map_smul,smul_eq_mul]
  simpa using (hasDerivAt_id' (𝕜:=ℝ) t).mul_const (L x)

theorem Tangent.fixed {a : ℝ → E} (h₀ : a 0 = 0)
    (h : ∀ t, Tangent a 0 t) (t : ℝ) : a t = 0 := by
  let B := Module.finBasis ℝ E
  rw [← B.sum_repr (a t)]
  refine sum_eq_zero fun i _ => ?_
  let L := B.coord i
  have ha (s : ℝ) : HasDerivAt (fun r => L (a r)) 0 s := by
    simpa only [map_zero] using h s L
  have he : L (a t) = L (a 0) :=
    is_const_of_deriv_eq_zero (f:=fun s => L (a s))
      (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) _ _
  rw [h₀,map_zero] at he
  change L (a t) • B i = 0
  rw [he,zero_smul]

theorem Tangent.rigid {a : ℝ → E} (L : E →ₗ[ℝ] E)
    (ha : a 0 = 0) (h : ∀ s, Tangent a (L (a s)) s)
    (hL : ∀ v, (L^d) v = 0) (t : ℝ) : a t = 0 := by
  suffices hrec : ∀ j : ℕ, (∀ s, (L^j) (a s) = 0) → ∀ s, a s = 0 from
    hrec d (fun s => hL (a s)) t
  intro j
  induction j with
  | zero => simp
  | succ j hj =>
    intro hm
    apply hj
    apply Tangent.fixed
    · rw [ha,map_zero]
    intro s
    have hx := (h s).map (L^j)
    rw [show (L^j) (L (a s)) = 0 by rw [← mul_apply_eq_comp,← pow_succ,hm]] at hx
    exact hx
end

variable [FiniteDimensional ℝ R]

theorem Law.series_add (h : Law M) (hd : 0 < d) (hp : P^(d+1) = ⊥)
    (hx : Deep P 1 x) (hy : Deep P 1 y) :
    series M d (x+y) = series M d x + series M d y +
      fuse M (series M d x) (series M d y) := by
  let X := series M d x
  let B := fun s : ℝ => series M d (s • y)
  let A := fun s : ℝ => series M d (x+s • y)
  let F := fun s => A s - (X + B s + fuse M X (B s))
  have hu (s : ℝ) : Tangent F (fusion M y (F s)) s := by
    have ha : Tangent A (y + fuse M y (A s)) s := by
      have hv : Tangent (fun t : ℝ => x+t • y) y s := by
        simpa only [zero_add] using (Tangent.const x).add (Tangent.line y (t:=s))
      exact hv.series_of h (hx.add (hy.scale s)) hy hd hp
    have hb : Tangent B (y + fuse M y (B s)) s :=
      (Tangent.line y).series_of h (hy.scale s) hy hd hp
    have he : Tangent F _ s :=
      ha.sub (((Tangent.const X).add hb).add (hb.map (fusion M X)))
    change Tangent F _ s
    convert he using 1
    change fuse M y (A s - (X + B s + fuse M X (B s))) =
      y + fuse M y (A s) - (0+(y+fuse M y (B s))+fuse M X (y+fuse M y (B s)))
    rw [fuse_sub_right,fuse_add_right,fuse_add_right,fuse_add_right,h.comm X y,
      ← h.assoc y X _,h.comm y X,h.assoc]
    abel
  have ht : ∀ j : ℕ, ∀ v : I → R, Deep P j (((fusion M y)^j) v) := by
    intro j v
    induction j with
    | zero => exact Deep.none _ _
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact (hy.fused ih M).lower (by omega)
  have hf : F 0 = 0 := by simp [F,A,X,B]
  have hn : F 1 = 0 := Tangent.rigid _ hf hu
    (fun v => (ht (d+1) v).vanish hp (by omega)) 1
  simpa only [F,A,B,X,one_smul,sub_eq_zero] using hn

end LogRank.Square.Fast.Brook

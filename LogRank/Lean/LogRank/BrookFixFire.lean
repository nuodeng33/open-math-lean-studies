module

public import LogRank.BrookPlugDual

/-! Integrate only linear functionals. At fixed letters the marked firing rule is linear. -/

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


theorem Tangent.fixed_fire (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    {A : ℝ → I → R →ₗ[ℝ] ℝ} {u : I → R →ₗ[ℝ] ℝ}
    (ha : ∀ i, Tangent (fun s => A s i) (u i) t)
    (M : Matrix I (I × I) ℝ) (w τ v : I → ℝ) :
    Tangent (fun s => fire M d w τ v (fun i => showAt d (A s i) x 1))
      (fire M d w τ v (fun i => showAt d (u i) x 1)) t := by
  have h (o : I) : Tangent
      (fun s => shift M d w τ (fun i => showAt d (A s i) x 1) o)
      (shift M d w τ (fun i => showAt d (u i) x 1) o) t := by
    unfold shift treat
    apply Tangent.sum
    intro n _
    apply Tangent.sum
    intro i _
    apply Tangent.sum
    intro p _
    exact ((ha i).fixed_word hx hp p).scale (invChain M w n o (i,p) * ∏ j, τ (p j))
  unfold fire
  apply Tangent.sum
  intro o _
  exact ((h o).scale (v o)).map (LinearMap.mul ℝ (FieldOf I) (variableAt o))

omit [Fintype I] in
theorem wordPart_null (p : Tape I n) : wordPart p 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordPart,part_zero,ih]

theorem fire_null (M : Matrix I (I × I) ℝ) (d : ℕ) (w τ v : I → ℝ) :
    fire M d w τ v (fun _ => 0) = 0 := by
  simp only [fire,shift,treat,wordPart_null,smul_zero,sum_const_zero,mul_zero]

omit [Fintype I] in
theorem Tangent.same_change {A B Z : ℝ → FieldOf I}
    (ha : ∀ s, Tangent A (Z s) s) (hb : ∀ s, Tangent B (Z s) s) (T t : ℝ) :
    A T - A t = B T - B t := by
  have hc (s : ℝ) : Tangent (fun a => A a - B a) 0 s := by
    simpa only [sub_self] using (ha s).sub (hb s)
  suffices h : A T - B T = A t - B t by
    rw [show A T = A t - B t + B T from sub_eq_iff_eq_add.mp h]
    abel
  funext g
  have hd (L : ℂ →ₗ[ℝ] ℝ) (s : ℝ) :
      HasDerivAt (fun z => L ((A z - B z) g)) 0 s := by
    simpa only [Pi.zero_apply,map_zero] using (hc s).coord g L
  have he (L : ℂ →ₗ[ℝ] ℝ) : L ((A T - B T) g) = L ((A t - B t) g) :=
    is_const_of_deriv_eq_zero (f:=fun z => L ((A z - B z) g))
      (fun s => (hd L s).differentiableAt) (fun s => (hd L s).deriv) _ _
  exact Complex.ext (he Complex.reLm) (he Complex.imLm)

end LogRank.Square.Fast.Brook
